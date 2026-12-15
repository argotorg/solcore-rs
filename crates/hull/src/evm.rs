//! Shared fork and proposal selection for EVM code generation.

use std::{fmt, str::FromStr};

use hir::{
    Db,
    diag::{Diagnostic, DiagnosticCode},
    span::Span,
};
pub use sonatina_triple::EvmVersion;

pub struct Opcode {
    name: &'static str,
    pub byte: u8,
    pub inputs: usize,
    pub outputs: usize,
}

struct Proposal {
    number: u16,
    default: bool,
    opcodes: &'static [Opcode],
}

const fn op(name: &'static str, byte: u8, inputs: usize, outputs: usize) -> Opcode {
    Opcode {
        name,
        byte,
        inputs,
        outputs,
    }
}

fn find_proposal_opcode(name: &str) -> Option<(usize, &'static Proposal, &'static Opcode)> {
    PROPOSALS.iter().enumerate().find_map(|(index, proposal)| {
        proposal
            .opcodes
            .iter()
            .find(|opcode| opcode.name == name)
            .map(|opcode| (index, proposal, opcode))
    })
}

pub fn is_proposal_builtin(name: &str) -> bool {
    find_proposal_opcode(name).is_some()
}

// Keep the default proposals first, so a conflict names the added proposal first.
const PROPOSALS: &[Proposal] = &[
    Proposal {
        number: 8141,
        default: true,
        opcodes: &[
            op("approve", 0xaa, 3, 0),
            op("txparam", 0xb0, 1, 1),
            op("framedataload", 0xb1, 2, 1),
            op("framedatacopy", 0xb2, 4, 0),
            op("frameparam", 0xb3, 2, 1),
            op("hasclaim", 0xb4, 3, 1),
        ],
    },
    Proposal {
        number: 7851,
        default: true,
        opcodes: &[op("setselfdelegate", 0xa7, 1, 0)],
    },
    Proposal {
        number: 8151,
        default: true,
        opcodes: &[],
    },
    Proposal {
        number: 8483,
        default: true,
        opcodes: &[],
    },
    Proposal {
        number: 7906,
        default: false,
        opcodes: &[op("txtrace", 0xb6, 2, 1), op("eventdatacopy", 0xb7, 4, 0)],
    },
    Proposal {
        number: 8250,
        default: false,
        opcodes: &[],
    },
    Proposal {
        number: 8298,
        default: false,
        opcodes: &[op("setcodefrom", 0xa7, 1, 1)],
    },
];

const _: () = assert!(PROPOSALS.len() <= u16::BITS as usize);

impl Proposal {
    fn shared_byte(&self, other: &Self) -> Option<u8> {
        self.opcodes.iter().find_map(|opcode| {
            other
                .opcodes
                .iter()
                .any(|other| other.byte == opcode.byte)
                .then_some(opcode.byte)
        })
    }

    fn enabling_target(&self) -> String {
        let mut value = "bogota".to_owned();
        if !self.default {
            for other in PROPOSALS.iter().filter(|proposal| proposal.default) {
                if self.shared_byte(other).is_some() {
                    value.push_str(&format!("-{}", other.number));
                }
            }
            value.push_str(&format!("+{}", self.number));
        }
        value
    }
}

/// An EVM fork and its enabled draft proposals.
#[derive(Clone, Copy, Debug)]
pub struct EvmTarget {
    fork: EvmVersion,
    enabled: u16,
}

impl From<EvmVersion> for EvmTarget {
    fn from(fork: EvmVersion) -> Self {
        let mut enabled = 0;
        if fork >= EvmVersion::Bogota {
            for (index, proposal) in PROPOSALS.iter().enumerate() {
                if proposal.default {
                    enabled |= 1 << index;
                }
            }
        }
        Self { fork, enabled }
    }
}

impl FromStr for EvmTarget {
    type Err = TargetError;

    fn from_str(value: &str) -> Result<Self, Self::Err> {
        let suffix_start = value.find(['+', '-']).unwrap_or(value.len());
        let (fork, mut suffix) = value.split_at(suffix_start);
        let fork = match fork {
            "osaka" => EvmVersion::Osaka,
            "amsterdam" => EvmVersion::Amsterdam,
            "bogota" => EvmVersion::Bogota,
            _ => {
                return Err(TargetError::option(format!(
                    "--evm-version must be one of osaka, amsterdam, or bogota, got `{fork}`"
                )));
            }
        };
        if !suffix.is_empty() && fork < EvmVersion::Bogota {
            return Err(TargetError::option(format!(
                "proposal suffixes require bogota; use `{value_without_suffix}` without a suffix or write bogota with the suffix",
                value_without_suffix = &value[..suffix_start]
            )));
        }

        let mut target = Self::from(fork);
        while !suffix.is_empty() {
            let (sign, rest) = suffix.split_at(1);
            let end = rest.find(['+', '-']).unwrap_or(rest.len());
            let (number, remaining) = rest.split_at(end);
            suffix = remaining;
            let Ok(number) = number.parse::<u16>() else {
                return Err(TargetError::option(format!(
                    "expected an EIP number after `{sign}` in --evm-version, got `{number}`"
                )));
            };
            let Some(index) = PROPOSALS
                .iter()
                .position(|proposal| proposal.number == number)
            else {
                let supported = PROPOSALS
                    .iter()
                    .map(|proposal| proposal.number.to_string())
                    .collect::<Vec<_>>()
                    .join(", ");
                return Err(TargetError::option(format!(
                    "unknown EIP-{number} in --evm-version; Bogota accepts {supported}"
                )));
            };
            if sign == "+" {
                target.enabled |= 1 << index;
            } else if target.is_enabled(index) {
                target.enabled &= !(1 << index);
            } else {
                return Err(TargetError::option(format!(
                    "EIP-{number} is already off; remove an enabled proposal or write {} to enable it",
                    PROPOSALS[index].enabling_target()
                )));
            }
        }
        for (index, proposal) in PROPOSALS
            .iter()
            .enumerate()
            .filter(|(index, _)| target.is_enabled(*index))
        {
            for (other_index, other) in PROPOSALS[..index].iter().enumerate() {
                if target.is_enabled(other_index)
                    && let Some(byte) = proposal.shared_byte(other)
                {
                    let value = proposal.enabling_target();
                    return Err(TargetError {
                        code: DiagnosticCode::EVM_OPCODE_CONFLICT,
                        message: format!(
                            "EIP-{} and EIP-{} both define opcode 0x{byte:02x}; write {value}",
                            proposal.number, other.number
                        ),
                    });
                }
            }
        }
        Ok(target)
    }
}

impl EvmTarget {
    pub fn fork(self) -> EvmVersion {
        self.fork
    }

    fn is_enabled(self, index: usize) -> bool {
        self.enabled & (1 << index) != 0
    }

    /// Checks a draft builtin's availability and returns its opcode metadata.
    pub fn proposal_opcode(self, name: &str) -> Result<Option<&'static Opcode>, TargetError> {
        let Some((index, proposal, opcode)) = find_proposal_opcode(name) else {
            return Ok(None);
        };
        if self.fork < EvmVersion::Bogota {
            return Err(TargetError {
                code: DiagnosticCode::EVM_INSTRUCTION_FORK,
                message: format!("builtin `{name}` requires bogota or a later EVM version"),
            });
        }
        if !self.is_enabled(index) {
            return Err(TargetError {
                code: DiagnosticCode::EVM_INSTRUCTION_PROPOSAL,
                message: format!(
                    "builtin `{name}` requires EIP-{}; use --evm-version {}",
                    proposal.number,
                    proposal.enabling_target()
                ),
            });
        }
        Ok(Some(opcode))
    }
}

#[derive(Debug)]
pub struct TargetError {
    code: &'static str,
    message: String,
}

impl TargetError {
    fn option(message: String) -> Self {
        Self {
            code: DiagnosticCode::EVM_PROPOSAL_OPTION,
            message,
        }
    }

    pub fn at<'db>(self, db: &'db dyn Db, span: Span<'db>) -> Diagnostic {
        Diagnostic::error(self.message)
            .with_code(self.code)
            .with_primary_label(db, span, None::<String>)
    }
}

impl fmt::Display for TargetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "error[{}]: {}", self.code, self.message)
    }
}

impl std::error::Error for TargetError {}
