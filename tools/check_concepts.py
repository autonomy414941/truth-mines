"""Validate concept admission and reconcile landmark claims against compiled declarations."""

from __future__ import annotations

import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import urlsplit

if __package__:
    from . import check_submission as static
    from .lean_targets import local_import_graph, module_name, module_path
else:
    import check_submission as static
    from lean_targets import local_import_graph, module_name, module_path
from concept_contract import Edge, check_pointers, classify, pinned_claims, require_pairs, validate_graph
from verify_certificates import load_manifest


def strict_header(root: Path, rel: str) -> list[Edge]:
    path = root / rel
    if path.is_symlink() or path.resolve() != path:
        raise ValueError(f"Symlink in concept path {rel}")
    text = path.read_text(encoding="utf-8")
    stripped = static.strip_lean_comments_and_strings(text)
    findings = static.check_lean_static_text(text, rel, root=root, stripped_text=stripped)
    for finding in findings:
        if finding.severity == "error":
            raise ValueError(f"{rel}:{finding.line} {finding.message}")
    lines = [line.strip() for line in stripped.splitlines() if line.strip()]
    if not lines or lines[0] != "module":
        raise ValueError(f"Expected module in {rel}")
    if rel.endswith("/Theorem.lean") and re.search(
            r"@\s*\[|\b(?:attribute|instance|syntax|macro|notation|infix[lr]?|prefix|postfix|export|elab)\b",
            stripped):
        raise ValueError(f"Unexpected public machinery in gateway {rel}")
    edges = []
    body = False
    for line in lines[1:]:
        match = re.fullmatch(r"(public\s+)?import\s+([A-Za-z0-9_.]+)", line)
        if match and not body:
            edges.append(Edge(match[2], bool(match[1])))
        elif re.search(r"\b(?:import|prelude)\b", line):
            raise ValueError(f"Unsupported import form in {rel}: {line}")
        else:
            body = True
    if [e.target for e in edges] != [m for _, m in static.extract_lean_header_imports(text)]:
        raise ValueError(f"Header readers disagree for {rel}")
    return edges


def read_graph(root: Path) -> dict[str, list[Edge]]:
    graph = {}
    for rel, targets in local_import_graph(root).items():
        module = module_name(rel)
        if not module or module_path(module) != rel or module in graph:
            raise ValueError(f"Ambiguous library path {rel}")
        role = classify(module)
        graph[module] = [Edge(t) for t in targets] if role.legacy else strict_header(root, rel)
    validate_graph(graph)
    return graph


def inventory_from_audit(graph: dict[str, list[Edge]], results: list[dict]) -> dict[str, set[str]]:
    expected = {module_path(m) for m in graph if not classify(m).legacy}
    actual = {entry["file"] for entry in results}
    if actual != expected:
        raise ValueError(f"Unexpected or missing results {sorted(actual ^ expected)}")
    return require_pairs(expected, results)


def unique_object(pairs):
    record = dict(pairs)
    if len(record) != len(pairs):
        raise ValueError("Duplicate JSON property")
    return record


def string(value):
    if not isinstance(value, str) or not value.strip() or value.strip() != value:
        raise ValueError("Expected nonempty trimmed string")
    return value


def array(value):
    if not isinstance(value, list):
        raise ValueError("Expected JSON array")
    return value


def fields(value, required):
    if not isinstance(value, dict) or required != value.keys():
        raise ValueError(f"Expected fields {required}")
    for key in required:
        string(value[key])


def validate_index(root: Path, graph: dict, inventory: dict, tracked: set[str]) -> int:
    required = {"schema_version", "id", "title", "sources", "questions", "methods"}
    credits = {"posed_by", "solved_by", "formalized_by"}
    optional = credits | {"problem_id", "papers", "certificates", "related"}
    ids, related, covered = set(), set(), set()
    index = root / "landmarks"
    if index.is_symlink():
        raise ValueError("Landmark root must be a directory inside the tree")
    for path in sorted(index.iterdir()) if index.exists() else []:
        if path.is_symlink() or not path.is_file() or path.suffix != ".json":
            raise ValueError(f"Invalid landmark path {path.name}")
        obj = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
        if not isinstance(obj, dict) or not required <= obj.keys() or obj.keys() - required - optional:
            raise ValueError(f"Wrong landmark fields in {path.name}")
        key = string(obj["id"])
        if (key != path.stem or key in ids or not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", key)
                or type(obj["schema_version"]) is not int or obj["schema_version"] != 1):
            raise ValueError(f"Bad ID or version in {path.name}")
        ids.add(key)
        string(obj["title"])
        if "problem_id" in obj:
            string(obj["problem_id"])
        for field in credits | {"related", "papers"}:
            values = [string(v) for v in array(obj.get(field, []))]
            if len(values) != len(set(values)):
                raise ValueError(f"Repeated {field} in {key}")
        related.update(obj.get("related", []))
        for p in obj.get("papers", []):
            f = root / p
            if not p.startswith("papers/") or p not in tracked or not f.is_file() or f.resolve() != f:
                raise ValueError(f"Untracked or unsafe paper {p}")
        for ref in array(obj.get("certificates", [])):
            fields(ref, {"family", "claim"})
            family = ref["family"]
            if not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9_-]*", family):
                raise ValueError(f"Invalid certificate family {family}")
            family_dir = root / "certificates" / family
            if family_dir.resolve() != family_dir:
                raise ValueError("Symlink in certificate path")
            manifest, errors = load_manifest(root, family_dir)
            if errors or not manifest or ref["claim"] not in {c.id for c in manifest.claims}:
                raise ValueError(f"Unknown certificate reference in {key}")
        if not array(obj["sources"]):
            raise ValueError(f"Missing source in {key}")
        for source in obj["sources"]:
            fields(source, {"kind", "url", "locator"})
            url = urlsplit(source["url"])
            if source["kind"] not in {"paper", "arxiv", "doi", "hexagon", "repository"}:
                raise ValueError(f"Unrecognized source kind in {key}")
            if url.scheme != "https" or not url.hostname or url.username is not None or any(c.isspace() for c in source["url"]):
                raise ValueError(f"Invalid source URL in {key}")
        questions, methods = [], []
        for q in array(obj["questions"]):
            fields(q, {"module", "claim", "role"})
            if q["role"] not in {"law", "example", "boundary"}:
                raise ValueError(f"Invalid claim role in {key}")
            questions.append((q["module"], q["claim"]))
            covered.add(q["claim"])
        for method in array(obj["methods"]):
            fields(method, {"module"})
            methods.append(method["module"])
        check_pointers(graph, inventory, questions, methods)
    if related - ids:
        raise ValueError(f"Unresolved landmark IDs {sorted(related - ids)}")
    missing = set().union(*inventory.values()) - covered
    if missing:
        raise ValueError(f"Missing pins for {sorted(missing)}")
    return len(ids)


def complete_graph(root: Path) -> dict[str, list[Edge]]:
    if not (root / "TruthMines").is_dir():
        raise ValueError("Run in a complete checkout at the repository root")
    listing = subprocess.check_output(["git", "ls-files", "-t", "-z", "--", "TruthMines", "landmarks"], cwd=root, text=True)
    if any(name.startswith("S ") for name in listing.split("\0")):
        raise ValueError("A sparse checkout cannot establish graph coverage")
    return read_graph(root)


def check_index(root: Path, graph: dict, inventory: dict) -> int:
    tracked = set(subprocess.check_output(["git", "ls-files", "-z", "--", "papers"],
                                          cwd=root, text=True).split("\0"))
    return validate_index(root, graph, inventory, tracked)


def check_static(root: Path) -> None:
    graph = complete_graph(root)
    inventory = pinned_claims(root)
    check_index(root, graph, inventory)
    for module in graph:
        if classify(module).kind == "Statement" and not inventory.get(module):
            raise ValueError(f"Missing landmark for {module}")


def main() -> None:
    root = Path.cwd().resolve()
    graph = complete_graph(root)
    files = sorted(module_path(m) for m in graph if not classify(m).legacy)
    results = []
    for i in range(0, len(files), 32):
        proc = subprocess.run([sys.executable, "-E", "-B", "tools/verify_lean.py", "--compiled",
                               "--require-compiled", "--json", *files[i:i+32]], stdout=subprocess.PIPE, text=True)
        if proc.returncode:
            raise ValueError(f"Compiled audit failed. {proc.stdout[-1800:]}")
        results.extend(json.loads(proc.stdout)["results"])
    inventory = inventory_from_audit(graph, results)
    count = check_index(root, graph, inventory)
    print(f"Concept audit passed. Modules={len(graph)}, concept files={len(files)}, "
          f"claims={sum(map(len, inventory.values()))}, landmarks={count}.")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, ValueError, OSError, TypeError) as exc:
        sys.exit(f"Concept audit failed: {exc}")
