"""Compare typed body graphs and their evidence. Store order is independent of graph edges."""
from collections import Counter, defaultdict
import re


def function_arities(tokens):
    for i, token in enumerate(tokens[:-1]):
        if token not in ("fn", "function") or tokens[i + 1] != "(":
            continue
        depth, count = 0, 0 if tokens[i + 2] == ")" else 1
        for part in tokens[i + 2:]:
            if part == ")" and depth == 0:
                break
            if part in ("(", "<", "["):
                depth += 1
            elif part in (")", ">", "]"):
                depth -= 1
            elif part == "," and depth == 0:
                count += 1
        yield count


def impl_type(ty, leaves, arities):
    """SAIL's head_ty spelling for the resolved native type of an impl head."""
    kind, t = next(iter(ty.items()))
    if kind == "parameter":
        return "$" + str(t["id"]["index"])
    if kind == "constructor":
        ident = t["id"]
        if "declaration" in ident:
            return leaves[ident["declaration"]["id"]["declId"]]
        b = ident["builtin"]["type"]
        if isinstance(b, dict) and "fixed" in b:
            n = b["fixed"]["type"]
            return ("int" if n["signed"] else "uint") + n["width"][1:]
        return {"unit": "()", "memoryArray": "array"}.get(b, b)
    if kind == "application":
        args = []
        while "application" in ty:
            t = ty["application"]
            args.append(t["argument"])
            ty = t["function"]
        return impl_type(ty, leaves, arities) + "(" + ",".join(impl_type(a, leaves, arities) for a in reversed(args)) + ")"
    if kind == "product":
        return "(" + impl_type(t["left"], leaves, arities) + "," + impl_type(t["right"], leaves, arities) + ")"
    if kind == "mapping":
        return "mapping(" + impl_type(t["key"], leaves, arities) + "," + impl_type(t["value"], leaves, arities) + ")"
    if kind in ("proxy", "comptime"):
        return ("Proxy" if kind == "proxy" else kind) + "(" + impl_type(t["inner"], leaves, arities) + ")"
    if kind == "function":
        # The checker packs multiple parameters into a product, including unary product arguments.
        n = next(arities, None)
        if n is None:
            raise KeyError("function arity")
        tail, args = t["parameter"], []
        if n == 0 and tail != {"constructor": {"id": {"builtin": {"type": "unit"}}}}:
            raise KeyError("function arity")
        for _ in range(max(0, n - 1)):
            if "product" not in tail:
                raise KeyError("function arity")
            args.append(tail["product"]["left"])
            tail = tail["product"]["right"]
        if n:
            args.append(tail)
        params = ",".join(impl_type(a, leaves, arities) for a in args)
        return "fn(" + params + ")->" + impl_type(t["result"], leaves, arities)
    raise ValueError(f"unexpected type in an implementation head: {ty}")


def index(rows, sources, side, writer_names=()):
    names, methods, counts = {}, set(), {}
    leaves = {r["key"]: r["leaf"] for r in rows if r.get("kind") == "id" and r.get("leaf")}
    for r in rows:
        if r.get("kind") != "id":
            continue
        if "name" in r:
            name = r["name"]
            if r.get("impl") is not None:
                methods.add(r["key"])
        elif r["impl"] is None:
            if r["stem"] == "std:builtinsum." and r["leaf"] in ("sum", "invokable", "Str"):
                name = "prelude:" + r["leaf"]
            else:
                name = r["stem"] + r["leaf"]
        else:
            impl = r["impl"]
            params = {n: f"${i}" for i, n in enumerate(impl["parameters"])}
            def tokens_at(span):
                text = sources[(r["stem"].split(":", 1)[0], r["file"])][span[0]:span[1]].decode()
                tokens = re.findall(r"//[^\n]*|/\*[\s\S]*?\*/|=>|\w+|[^\s]", text)
                return [t for t in tokens if not t.startswith(("//", "/*"))]
            def head(tokens):
                ops = {"<": "(", ">": ")", "=>": ","}
                return "".join(params.get(t, ops.get(t, t)) for t in tokens)
            written = [tokens_at(span) for span in impl["arguments"]]
            name = r["stem"] + "impl#" + impl["trait"] + "<" + ",".join(map(head, written)) + ">"
            if resolved := impl.get("resolved"):
                trait = resolved["trait"]
                trait = leaves[trait["declaration"]["id"]["declId"]] if "declaration" in trait else impl["trait"]
                prefix = r["stem"] + "impl#" + trait + "<"
                terms = [resolved["subject"], *resolved["arguments"]]
                try:
                    types = [impl_type(t, leaves, function_arities(tokens)) for t, tokens in
                             zip(terms, written, strict=True)]
                except KeyError as error:
                    if error.args != ("function arity",):
                        raise
                    # An alias can hide a function's written arity. Test the writer's arities
                    # against the entire resolved head. Several fits do not identify an impl.
                    fits = []
                    # A numbered head contributes the same arity evidence as its first occurrence.
                    heads = {re.sub(r"(?<=>)#[1-9][0-9]*$", "", n) for n in writer_names}
                    for candidate in sorted(heads):
                        if not candidate.startswith(prefix) or not candidate.endswith(">") or "fn(" not in candidate:
                            continue
                        arities = function_arities(re.findall(r"->|\w+|[^\s]", candidate[len(prefix):-1]))
                        try:
                            types = [impl_type(t, leaves, arities) for t in terms]
                        except KeyError as err:
                            if err.args != ("function arity",):
                                raise
                            continue
                        if prefix + ",".join(types) + ">" == candidate:
                            fits.append(candidate)
                    if len(fits) > 1:
                        raise ValueError(f"ambiguous function arity in {name}: {sorted(fits)}")
                    if fits:
                        name = fits[0]
                else:
                    name = prefix + ",".join(types) + ">"
            # Native declarations are emitted in module and source order.
            ordinal = counts.get(name, 0)
            counts[name] = ordinal + 1
            if ordinal:
                name += f"#{ordinal}"
            methods.add(r["key"])
        if r["key"] in names:
            raise ValueError(f"duplicate {side} declaration id {r['key']}")
        names[r["key"]] = name
    bodies = {}
    for r in rows:
        if r.get("kind") not in ("body", "refused"):
            continue
        name = r["name"]
        if side == "native" and not (r["kind"] == "refused" and r.get("qualified")):
            owner, method = name.rsplit("/", 1)
            name = names[owner] + ("." + method if owner in methods else "")
        if name in bodies:
            raise ValueError(f"ambiguous {side} body identity {name}")
        bodies[name] = r
    return names, bodies


def translate(obj, ids, side, *, discard_spans=False, occurrences=None):
    if isinstance(obj, list):
        return [translate(x, ids, side, discard_spans=discard_spans, occurrences=occurrences) for x in obj]
    if not isinstance(obj, dict):
        return obj
    if set(obj) == {"declId"}:
        key = obj["declId"]
        return {"declaration": ids.get(key, f"<unmapped {side} {key}>")}
    if discard_spans and set(obj) == {"sourceSpan"}:
        return None
    out = {k: translate(v, ids, side, discard_spans=discard_spans, occurrences=occurrences) for k, v in obj.items()}
    if occurrences is not None and set(obj) == {"occurrence"}:
        out["occurrence"]["index"] = occurrences[obj["occurrence"]["index"]]
    return out


def payload(node):
    return next(iter(node.values()))["node"]


def idx(node):
    return payload(node)["id"]["occurrence"]["index"]


def edges(x):
    if isinstance(x, dict):
        if set(x) == {"occurrence"}:
            yield x["occurrence"]["index"]
        else:
            for k in sorted(x):
                yield from edges(x[k])
    elif isinstance(x, list):
        for item in x:
            yield from edges(item)


def canonical(row, ids, side, *, normalize):
    source = row["source"]
    nodes = source["nodes"]
    order = None
    if normalize:
        by_id = {idx(n): n for n in nodes}
        if len(by_id) != len(nodes):
            raise ValueError(f"duplicate node in {row['name']}")
        order = {}
        def visit(i):
            if i not in order:
                order[i] = len(order)
                for child in edges(payload(by_id[i])["form"]):
                    visit(child)
        for i in edges(source["roots"]):
            visit(i)
        for i in sorted(by_id):  # Include disconnected nodes.
            visit(i)
        nodes = [by_id[i] for i in order]
    data = {"nodes": nodes, "roots": source["roots"], "inputs": source["inputs"], "sourceOwner": source["owner"],
            "owner": row["owner"],
            **{k: row[k] for k in ("type", "resultType", "returnComptime", "requirements")}}
    return translate(data, ids, side, discard_spans=normalize, occurrences=order)


MISSING = {"absent": True}


def first(a, b, at=()):
    if type(a) is not type(b):
        return at, a, b
    if isinstance(a, dict):
        for k in sorted(a.keys() | b.keys()):
            if k not in a or k not in b:
                return at + (k,), a.get(k, MISSING), b.get(k, MISSING)
            if a[k] != b[k]:
                return first(a[k], b[k], at + (k,))
    elif isinstance(a, list):
        for i, (x, y) in enumerate(zip(a, b)):
            if x != y:
                return first(x, y, at + (i,))
        if len(a) != len(b):
            i = min(len(a), len(b))
            return at + (i,), a[i] if i < len(a) else MISSING, b[i] if i < len(b) else MISSING
    return at, a, b


def tag(node):
    form = payload(node)["form"]
    return next(iter(node)) + "." + (form if isinstance(form, str) else next(iter(form)))


def body_diff(a, b, ai, bi):
    if canonical(a, ai, "native", normalize=False) == canonical(b, bi, "sail", normalize=False):
        return {"class": "equal"}
    a, b = canonical(a, ai, "native", normalize=True), canonical(b, bi, "sail", normalize=True)
    if a == b:
        return {"class": "normalized", "normalization": "source-spans and rooted occurrence numbering"}
    for i in range(max(len(a["nodes"]), len(b["nodes"]))):
        left, right = (obj["nodes"][i] if i < len(obj["nodes"]) else None for obj in (a, b))
        if left == right:
            continue
        if left is None or right is None or tag(left) != tag(right):
            category = "node form"
        elif payload(left)["form"] != payload(right)["form"]:
            category = "form operands"
        else:
            category = "node metadata"
        path, x, y = first(left, right)
        return {"class": category, "node": i, "path": list(path), "native": left, "sail": right,
                "firstValue": [x, y]}
    path, x, y = first(a, b)
    return {"class": path[0], "path": list(path), "native": x, "sail": y}


def compare(native, sail, sources, identity_sources):
    bi, bb = index(sail, sources, "sail")
    ai, aa = index(native, identity_sources, "native", set(bi.values()))
    ledger, by_file, counts, tags = [], defaultdict(Counter), Counter(), Counter()
    for file in sources:
        by_file[file] = Counter()
    for name in sorted(aa.keys() | bb.keys()):
        a, b = aa.get(name), bb.get(name)
        record = {"name": name, "file": (a or b)["file"]}
        if a is None or b is None:
            record["class"] = "missing native body" if not a else "missing SAIL body"
            present = a or b
            if present["kind"] == "refused":
                record["native" if a else "sail"] = present["reason"]
        elif a["kind"] == "refused" or b["kind"] == "refused":
            record.update({"class": "body refused", "native": a.get("reason"), "sail": b.get("reason")})
        else:
            record.update(body_diff(a, b, ai, bi))
            at, bt = ([tag(n) for n in sorted(r["source"]["nodes"], key=idx)] for r in (a, b))
            mode = "ordered" if at == bt else "permuted" if Counter(at) == Counter(bt) else "differentCounts"
            record["occurrenceSortedTags"] = mode
            tags[mode] += 1
        counts[record["class"]] += 1
        by_file[record["file"]][record["class"]] += 1
        ledger.append(record)
    return ledger, {"byFile": dict(by_file), "byClass": counts, "occurrenceSortedTags": tags,
                    "pairedBodies": sum(tags.values())}
