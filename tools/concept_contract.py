"""Shared readers for concept admission and paired audit reports.

The caller supplies complete module headers and audited claim names. This model
does not parse Lean or JSON, attest a declaration, or validate source metadata.
"""

from __future__ import annotations

from dataclasses import dataclass
from graphlib import TopologicalSorter
import hashlib
import json
from pathlib import Path
import re


@dataclass(frozen=True)
class Role:
    owner: str
    kind: str

    @property
    def legacy(self) -> bool:
        return self.kind in {"core", "result"}


def classify(name: str) -> Role:
    """Classify normalized module names. Legacy validation stays with its owner."""
    parts = name.split(".")
    if len(parts) < 4 or parts[0] != "TruthMines" or not all(parts):
        raise ValueError(f"Invalid library module {name}")
    _, domain, concept, *tail = parts
    if domain in {"Core", "Results"}:
        return Role(".".join(parts[:3]), "core" if domain == "Core" else "result")
    if not all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", p) for p in parts[1:]):
        raise ValueError(f"Invalid component in {name}")
    if tail in (["Statement"], ["Theorem"]):
        return Role(".".join(parts[:3]), tail[0])
    if len(tail) >= 2 and tail[0] == "Proof":
        return Role(".".join(parts[:3]), "Proof")
    raise ValueError(f"Unrecognized concept module {name}")


@dataclass(frozen=True)
class Edge:
    target: str
    public: bool = False


def check_edge(src: Role, edge: Edge, dst: Role) -> None:
    if src.legacy or dst.legacy:
        if src.legacy != dst.legacy:
            raise ValueError("Cross-layout import")
        return  # The production legacy gates still apply.
    same = src.owner == dst.owner
    if src.kind == "Statement":
        allowed = not same and dst.kind == "Statement" and edge.public
    elif src.kind == "Theorem":
        if same:
            allowed = (dst.kind == "Statement" and edge.public) or (
                dst.kind == "Proof" and not edge.public
            )
        else:
            allowed = dst.kind in {"Statement", "Theorem"} and not edge.public
    else:
        allowed = (dst.kind == "Statement"
                   or (not edge.public and dst.kind == ("Proof" if same else "Theorem")))
    if not allowed:
        raise ValueError(f"Disallowed {src.kind} import of {edge.target}")


def validate_graph(headers: dict[str, list[Edge]]) -> None:
    """Check both DAGs, ownership, closed pairs and proof reachability."""
    roles = {name: classify(name) for name in headers}
    owners = {r.owner for r in roles.values() if not r.legacy}
    dependencies = {owner: set() for owner in owners}
    files = {name: set() for name in headers}
    for name, edges in headers.items():
        src = roles[name]
        for edge in edges:
            if edge.target not in roles:
                if src.legacy and not edge.target.startswith("TruthMines."):
                    continue  # External legacy dependencies belong to the legacy gate.
                if edge.target.startswith("Mathlib.") and all(edge.target.split(".")) and not (
                    src.kind == "Theorem" and edge.public
                ):
                    continue
                raise ValueError(f"Missing or unsupported import {edge.target}")
            dst = roles[edge.target]
            check_edge(src, edge, dst)
            files[name].add(edge.target)
            if not src.legacy and src.owner != dst.owner:
                dependencies[src.owner].add(dst.owner)
    # A cycle in the owner graph need not be a cycle in the file graph.
    TopologicalSorter(files).prepare()
    TopologicalSorter(dependencies).prepare()
    stack = []
    for owner in sorted(owners):
        gateway = owner + ".Theorem"
        if Edge(owner + ".Statement", True) not in headers.get(gateway, []):
            raise ValueError(f"Missing gateway or direct public Statement import for {owner}")
        stack.append(gateway)
    reached = set()
    while stack:
        name = stack.pop()
        if name not in reached:
            reached.add(name)
            stack.extend(files[name])
    for name, role in roles.items():
        if role.kind == "Proof" and name not in reached:
            raise ValueError(f"Unreachable proof {name}")


def check_pointers(headers: dict[str, list[Edge]], inventory: dict[str, set[str]],
                   questions: list[tuple[str, str]], methods: list[str]) -> None:
    """Resolve one pin after graph validation, against an audited inventory."""
    if not questions or len(set(questions)) != len(questions) or len(set(methods)) != len(methods):
        raise ValueError("Empty questions or duplicate pointer")
    owners = set()
    for module, claim in questions:
        r = classify(module)
        if (r.kind != "Statement" or module not in headers
                or not claim.startswith(r.owner + ".Claim.")
                or claim not in inventory.get(module, set())):
            raise ValueError(f"Unknown question target {module} / {claim}")
        owners.add(r.owner)
    for module in methods:
        r = classify(module)
        if r.kind != "Proof" or r.owner not in owners or module not in headers:
            raise ValueError(f"Unknown method target {module}")


def concept_role(path: str) -> Role | None:
    """Return a recognized concept file. The static gate rejects unclassified paths."""
    if not path.startswith("TruthMines/") or not path.endswith(".lean"):
        return None
    parts = path[:-5].split("/")
    if parts[1] in {"Core", "Results"} or any("." in p for p in parts):
        return None
    try:
        return classify(".".join(parts))
    except ValueError:
        return None


def audit_pair(path: str) -> tuple[str, ...]:
    role = concept_role(path)
    if role is None:
        return ()
    prefix = role.owner.replace(".", "/")
    return tuple(f"{prefix}/{kind}.lean" for kind in ("Statement", "Theorem"))


def require_pairs(planned, results) -> dict[str, set[str]]:
    """Resolve a complete, compiled pair for each planned or reported concept."""
    pairs = {audit_pair(rel) for rel in planned if concept_role(rel)}
    audited = {}
    for entry in results:
        rel = entry.get("file", "")
        role = concept_role(rel)
        if role is None:
            continue
        pairs.add(audit_pair(rel))
        if rel in audited:
            raise ValueError(f"Duplicate concept result {rel}")
        if (entry.get("mode") != "lake-compiled" or entry.get("passed") is not True
                or entry.get("errors") or entry.get("disallowed_axioms") or entry.get("missing_axiom_reports")):
            raise ValueError(f"Failed compiled audit of {rel}")
        audited[rel] = entry
    inventory = {}
    for statement, theorem in sorted(pairs):
        if statement not in audited or theorem not in audited:
            raise ValueError(f"Missing compiled pair for {statement}")
        owner = concept_role(statement).owner
        names = set(audited[statement]["claim_bodies"])
        prefix = owner + ".Claim."
        if not names or any(not n.startswith(prefix) or not n[len(prefix):] for n in names):
            raise ValueError(f"Unrecognized claims in {statement}")
        gateway = audited[theorem]
        targets = {owner + "." + n[len(prefix):] for n in names}
        if targets != set(gateway["theorems"]) or targets != set(gateway["claim_bodies"]):
            raise ValueError(f"Unpaired claims for {owner}")
        inventory[owner + ".Statement"] = names
    return inventory


def pinned_claims(root: Path) -> dict[str, set[str]]:
    """Read the expected names. The static gate separately checks the complete schema."""
    inventory: dict[str, set[str]] = {}
    index = root / "landmarks"
    if index.is_symlink():
        raise ValueError("Symlink in landmark root")
    for path in index.glob("*.json"):
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"Invalid landmark path {path.name}")
        for q in json.loads(path.read_text(encoding="utf-8"))["questions"]:
            inventory.setdefault(q["module"], set()).add(q["claim"])
    return inventory


def audit_digest(files, inventory: dict[str, set[str]], revision: dict[str, str]) -> str:
    """Bind the unsharded target list and indexed names to one resolved checkout."""
    planned = sorted(files)
    paths = [p for p in planned if concept_role(p)]
    if not paths:
        return "none"
    if len(paths) != len(set(paths)):
        raise ValueError("Duplicate concept target")
    claims = {}
    for path in paths:
        role = concept_role(path)
        module = role.owner + ".Statement"
        if not inventory.get(module):
            raise ValueError(f"Missing claims for {module}")
        claims[module] = sorted(inventory[module])
    data = json.dumps([1, revision, planned, claims], sort_keys=True).encode()
    return hashlib.sha256(data).hexdigest()
