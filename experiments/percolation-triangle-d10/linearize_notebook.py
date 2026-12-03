"""Parse a Mathematica .nb file and print its Input and Code cells as linear Wolfram Language text.

Usage: python3 linearize_notebook.py FILE.nb
"""

import re
import sys

TOKEN = re.compile(
    r'\s+|\(\*.*?\*\)|"(?:[^"\\]|\\.)*"|[-+]?\d+\.?\d*(?:`[\d.]*)?(?:\*\^[-+]?\d+)?|[A-Za-z$][A-Za-z0-9$`]*|->|:>|[\[\]{},]|[^\s\w"\[\]{},]+',
    re.S,
)


def tokenize(text):
    pos = 0
    out = []
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m:
            raise SyntaxError(f"bad token at {pos}: {text[pos:pos + 40]!r}")
        tok = m.group(0)
        pos = m.end()
        if tok.isspace() or tok.startswith("(*"):
            continue
        out.append(tok)
    return out


class Expr:
    __slots__ = ("head", "args")

    def __init__(self, head, args):
        self.head, self.args = head, args

    def __repr__(self):
        return f"{self.head}[{', '.join(map(repr, self.args))}]"


def parse(tokens):
    pos = 0

    def primary():
        nonlocal pos
        tok = tokens[pos]
        pos += 1
        if tok == "{":
            node = Expr("List", seq("}"))
        elif tok.startswith('"'):
            node = Str(tok)
        else:
            node = tok
        while pos < len(tokens) and tokens[pos] == "[":
            pos += 1
            node = Expr(node, seq("]"))
        return node

    def expr():
        nonlocal pos
        parts = []
        while tokens[pos] not in (",", "]", "}"):
            if tokens[pos] in ("->", ":>"):
                op = tokens[pos]
                pos += 1
                left = parts[0] if len(parts) == 1 else Expr("Raw", parts)
                return Expr("Rule" if op == "->" else "RuleDelayed", [left, expr()])
            parts.append(primary())
        return parts[0] if len(parts) == 1 else Expr("Raw", parts)

    def seq(close):
        nonlocal pos
        items = []
        if tokens[pos] == close:
            pos += 1
            return items
        while True:
            items.append(expr())
            tok = tokens[pos]
            pos += 1
            if tok == close:
                return items
            if tok != ",":
                raise SyntaxError(f"expected , or {close}, got {tok!r}")

    return primary()


class Str(str):
    """A Wolfram string literal, kept with its escapes decoded."""

    def __new__(cls, literal):
        body = literal[1:-1]
        body = re.sub(r'\\(["\\])', r"\1", body)
        body = body.replace("\\n", "\n").replace("\\t", "\t").replace("\\<", "").replace("\\>", "")
        return super().__new__(cls, body)


NAMED = {
    "Rule": "->", "RuleDelayed": ":>", "NotEqual": "!=", "LessEqual": "<=", "GreaterEqual": ">=",
    "Equal": "==", "Times": "*", "IndentingNewLine": "\n", "LineSeparator": "\n", "InvisibleSpace": "",
    "Element": " \\[Element] ", "Infinity": "Infinity", "Pi": "Pi", "ImaginaryI": "I",
    "OpenCurlyDoubleQuote": '"', "CloseCurlyDoubleQuote": '"', "Star": " conv ", "Sqrt": "Sqrt@", "VerticalSeparator": "|",
    "InvisibleTimes": " ", "Equal": "==", "And": "&&", "Or": "||", "Not": "!", "Degree": "Degree",
    "Function": "&", "LeftDoubleBracket": "[[", "RightDoubleBracket": "]]",
}


def named(s):
    def rep(m):
        name = m.group(1)
        if name in NAMED:
            return NAMED[name]
        return name  # Greek and other letters become ASCII names, e.g. \[Tau] -> Tau
    return re.sub(r"\\\[([A-Za-z]+)\]", rep, s)


def mangle(s):
    """A name for a decorated symbol such as Xi_z^iota."""
    return re.sub(r"[^A-Za-z0-9]", "", named(s))


OPERATOR_CHARS = set(";-+&|=<>/*^@:.!?~%'")


def join_tokens(parts):
    """Concatenate the linear forms of the elements of a RowBox.  The elements are separate tokens, so two
    operator characters that meet at a boundary get a space between them: RowBox[{RowBox[{a, ";"}], ";"}] is
    CompoundExpression[a, Null, Null], whereas the text a;; would be read as Span."""
    out = ""
    for part in parts:
        if out and part and out[-1] in OPERATOR_CHARS and part[0] in OPERATOR_CHARS:
            out += " "
        out += part
    return out


def linear(box):
    if isinstance(box, str) and not isinstance(box, Expr):
        return named(box)
    h, a = box.head, box.args
    if h == "RowBox":
        return join_tokens(linear(x) for x in a[0].args)
    if h == "List":
        return "{" + ",".join(linear(x) for x in a) + "}"
    if h == "FractionBox":
        return f"(({linear(a[0])})/({linear(a[1])}))"
    if h == "SqrtBox":
        return f"Sqrt[{linear(a[0])}]"
    if h == "SuperscriptBox":
        sup = linear(a[1])
        if sup in ("Prime", "*", "Dagger", "\\[Prime]"):
            return f"Superscript[{linear(a[0])},{sup}]"
        return f"(({linear(a[0])})^({sup}))"
    if h == "SubscriptBox":
        return f"Subscript[{linear(a[0])},{linear(a[1])}]"
    if h == "SubsuperscriptBox":
        return f"Subsuperscript[{linear(a[0])},{linear(a[1])},{linear(a[2])}]"
    if h == "OverscriptBox":
        return f"Overscript[{linear(a[0])},{linear(a[1])}]"
    if h == "UnderscriptBox":
        return f"Underscript[{linear(a[0])},{linear(a[1])}]"
    if h == "UnderoverscriptBox":
        return f"Underoverscript[{linear(a[0])},{linear(a[1])},{linear(a[2])}]"
    if h in ("StyleBox", "FormBox", "TagBox", "ItemBox", "PaneBox", "BoxData", "Cell"):
        return linear(a[0])
    if h == "InterpretationBox":
        return linear(a[0])
    if h == "TemplateBox":
        return "TemplateBox[" + ",".join(linear(x) for x in a[0].args) + "]"
    if h == "GridBox":
        return "{" + ",".join("{" + ",".join(linear(c) for c in row.args) + "}" for row in a[0].args) + "}"
    if h == "Rule":
        return ""
    return f"<<{h}>>"


def cells(node, out):
    if isinstance(node, Expr):
        if node.head == "Cell" and len(node.args) >= 2 and isinstance(node.args[1], str) and not isinstance(node.args[1], Expr):
            style = str(node.args[1])
            content = node.args[0]
            if style in ("Input", "Code") and isinstance(content, Expr) and content.head == "BoxData":
                out.append(("Input", content.args[0]))
                return
            if style in ("Section", "Subsection", "Subsubsection", "Title", "Chapter"):
                out.append((style, content))
                return
        for x in node.args:
            cells(x, out)


def main():
    text = open(sys.argv[1], encoding="utf-8", errors="replace").read().replace("\r\n", "\n")
    text = re.sub(r"(?<!\\)\\\n", "", text)
    start = text.index("Notebook[")
    end = text.rindex("(* End of Notebook Content *)") if "(* End of Notebook Content *)" in text else len(text)
    tree = parse(tokenize(text[start:end]))
    found = []
    cells(tree, found)
    for style, content in found:
        if style == "Input":
            print("(* ---- In ---- *)")
            if isinstance(content, Expr) and content.head == "List":
                print("\n".join(linear(x) for x in content.args))
            else:
                print(linear(content))
        else:
            print(f"(* ==== {style}: {linear(content) if not isinstance(content, Expr) or content.head != 'TextData' else ''} ==== *)")


if __name__ == "__main__":
    main()
