//! Which source bindings are visible around one IR instruction, as lowering
//! records them and as the byte map carries them.
//!
//! A binding is named by its [`hull::BinderId`]. The record rides in the
//! post-optimization provenance of the instruction (see `compile.rs`), so it
//! reaches the byte map without any change to the bytes.

use std::fmt;

/// What the instruction does to the call stack, which decides what its `JUMP`
/// opcodes may say about the bindings that hold after them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Frame {
    /// Any other instruction.
    Plain,
    /// An internal call: the instruction after the call runs in another frame
    /// until the call returns.
    Call,
    /// A return: the instruction after it runs in the caller's frame.
    Return,
    /// A `break` or `continue`: control leaves the scopes of the statement, so
    /// the bindings that hold at the jump are not those that hold at its target.
    Jump,
}

impl Frame {
    fn letter(self) -> char {
        match self {
            Self::Plain => 'p',
            Self::Call => 'c',
            Self::Return => 'r',
            Self::Jump => 'j',
        }
    }

    fn from_letter(letter: &str) -> Option<Self> {
        Some(match letter {
            "p" => Self::Plain,
            "c" => Self::Call,
            "r" => Self::Return,
            "j" => Self::Jump,
            _ => return None,
        })
    }
}

/// What lowering knows about a visible binding's value at an instruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BindingValue {
    /// A runtime SSA value (instruction result or argument) carrying this
    /// backend value label.
    Label(u32),
    /// A compile-time constant or immediate 32-byte big-endian word.
    Constant([u8; 32]),
}

/// The visible bindings before and after one IR instruction, in the order they
/// were bound (outermost first), and the instruction's frame effect.
///
/// `before` holds while the instruction's own opcodes run; `after` holds once
/// the instruction has completed, which is later than `before` for the
/// instruction that completes a `let`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalsTag {
    /// The IR instruction, unique within its function. Opcodes of one run
    /// share it.
    pub inst: u32,
    pub before: Vec<u32>,
    pub after: Vec<u32>,
    /// For each binding of `before`, the value label or constant word that
    /// lowering recorded for the binding while the instruction runs, or `None`
    /// when no such value is known. As long as `before`.
    pub before_values: Vec<Option<BindingValue>>,
    /// The same for `after`: the value that holds the binding once the
    /// instruction has completed.
    pub after_values: Vec<Option<BindingValue>>,
    pub frame: Frame,
}

impl LocalsTag {
    /// `<inst>:<before ids>:<after ids>:<frame>`, with the ids comma-separated.
    /// An id with a label is written `<id>@<label>`, and one with a constant
    /// word is written `<id>=<hex>` (trimmed lowercase big-endian hex).
    pub(crate) fn encode(&self) -> String {
        let ids = |ids: &[u32], values: &[Option<BindingValue>]| {
            ids.iter()
                .enumerate()
                .map(|(at, id)| match values.get(at).copied().flatten() {
                    Some(BindingValue::Label(label)) => format!("{id}@{label}"),
                    Some(BindingValue::Constant(word)) => format!("{id}={}", encode_word(&word)),
                    None => id.to_string(),
                })
                .collect::<Vec<_>>()
                .join(",")
        };
        format!(
            "{}:{}:{}:{}",
            self.inst,
            ids(&self.before, &self.before_values),
            ids(&self.after, &self.after_values),
            self.frame.letter()
        )
    }

    pub(crate) fn parse(text: &str) -> Result<Self, String> {
        let mut parts = text.split(':');
        let mut next = |what: &str| {
            parts
                .next()
                .ok_or_else(|| format!("locals tag `{text}` has no {what}"))
        };
        let inst = next("instruction")?
            .parse()
            .map_err(|_| format!("locals tag `{text}` has an unreadable instruction"))?;
        let (before, before_values) = parse_ids(text, next("before list")?)?;
        let (after, after_values) = parse_ids(text, next("after list")?)?;
        let frame = Frame::from_letter(next("frame")?)
            .ok_or_else(|| format!("locals tag `{text}` has an unknown frame"))?;
        if parts.next().is_some() {
            return Err(format!("locals tag `{text}` has trailing fields"));
        }
        Ok(Self {
            inst,
            before,
            after,
            before_values,
            after_values,
            frame,
        })
    }
}

fn encode_word(word: &[u8; 32]) -> String {
    let Some(first) = word.iter().position(|&byte| byte != 0) else {
        return "0".to_owned();
    };
    let mut out = format!("{:x}", word[first]);
    for &byte in &word[first + 1..] {
        use fmt::Write;
        let _ = write!(&mut out, "{byte:02x}");
    }
    out
}

fn decode_word(text: &str, hex: &str) -> Result<[u8; 32], String> {
    if hex.is_empty() || hex.len() > 64 || !hex.bytes().all(|byte| byte.is_ascii_hexdigit()) {
        return Err(format!("locals tag `{text}` has an unreadable constant"));
    }
    let nibble = |byte: u8| match byte {
        b'0'..=b'9' => byte - b'0',
        b'a'..=b'f' => byte - b'a' + 10,
        b'A'..=b'F' => byte - b'A' + 10,
        _ => unreachable!(),
    };
    let mut word = [0u8; 32];
    let bytes = hex.as_bytes();
    let mut dest = 32usize;
    let mut i = bytes.len();
    while i > 0 {
        dest -= 1;
        let lo = nibble(bytes[i - 1]);
        let hi = if i >= 2 { nibble(bytes[i - 2]) } else { 0 };
        word[dest] = (hi << 4) | lo;
        i = i.saturating_sub(2);
    }
    Ok(word)
}

/// Binder ids and their values, as two lists of one length.
type Ids = (Vec<u32>, Vec<Option<BindingValue>>);

fn parse_ids(text: &str, ids: &str) -> Result<Ids, String> {
    if ids.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let number = |digits: &str, what: &str| {
        digits
            .parse()
            .map_err(|_| format!("locals tag `{text}` has an unreadable {what}"))
    };
    let entries = ids
        .split(',')
        .map(|entry| {
            if let Some((id, label)) = entry.split_once('@') {
                Ok((
                    number(id, "binder id")?,
                    Some(BindingValue::Label(number(label, "label")?)),
                ))
            } else if let Some((id, hex)) = entry.split_once('=') {
                Ok((
                    number(id, "binder id")?,
                    Some(BindingValue::Constant(decode_word(text, hex)?)),
                ))
            } else {
                Ok((number(entry, "binder id")?, None))
            }
        })
        .collect::<Result<Vec<_>, String>>()?;
    Ok(entries.into_iter().unzip())
}

impl fmt::Display for LocalsTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.encode())
    }
}
