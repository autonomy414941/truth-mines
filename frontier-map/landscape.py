"""Deterministic 30-field mathematical landscape coverage table (coordinates + fog of war)."""
from __future__ import annotations

import collections
import csv
import os
import re
from pathlib import Path
from typing import Mapping, Sequence

from venues import (
    ALL_MATH_ARXIV_CATEGORIES,
    normalize_arxiv_math_category,
)

LANDSCAPE_FIELDS = (
    "field_code",
    "field_name",
    "total_problems",
    "curated_count",
    "curated_open",
    "curated_bounded",
    "curated_claimed",
    "curated_settled",
    "truth_mines_count",
    "truth_mines_settled",
    "formal_conjectures_open",
    "external_open",
    "arxiv_recent",
    "aimpl_lists",
    "hexagon_works",
    "drift_moved",
    "coverage_tier",
)

COVERAGE_TIERS = ("high", "medium", "low", "blind_spot")
CURATED_TIERS = frozenset({"millennium", "landmark", "frontier", "watch"})
EXTERNAL_ORIGINS = frozenset(
    {
        "aimpl",
        "arxiv",
        "erdos",
        "github",
        "hexagon",
        "kourovka",
        "mathoverflow",
        "mathse",
        "oma",
        "opg",
        "wikipedia",
        "zenodo",
    }
)

# MathOverflow 2-letter subject tag prefix -> arXiv math.* category.
MO_PREFIX_TO_MATH_FIELD: dict[str, str] = {
    code.split(".")[1].lower(): code for code in ALL_MATH_ARXIV_CATEGORIES
}

# Exact normalized area / subject / tag string -> canonical arXiv math.* category.
AREA_TO_MATH_FIELD: dict[str, str] = {
    # Canonical arXiv human names (all 30)
    **{name.lower(): code for code, name in ALL_MATH_ARXIV_CATEGORIES.items()},
    # OMA extra.json / extra2.json / curated.json / AIMPL 17 subjects / curated.csv areas
    "commutative algebra": "math.AC",
    "algebraic geometry": "math.AG",
    "tropical geometry": "math.AG",
    "tropical-geometry": "math.AG",
    "analysis of pdes": "math.AP",
    "partial differential equations": "math.AP",
    "pde": "math.AP",
    "pdes": "math.AP",
    "partial-differential-equations": "math.AP",
    "fluid dynamics": "math.AP",
    "algebraic topology": "math.AT",
    "homotopy theory": "math.AT",
    "homotopy-theory": "math.AT",
    "classical analysis": "math.CA",
    "classical analysis and odes": "math.CA",
    "analysis": "math.CA",
    "real functions": "math.CA",
    "real analysis": "math.CA",
    "real-analysis": "math.CA",
    "harmonic analysis": "math.CA",
    "ordinary differential equations": "math.CA",
    "combinatorics": "math.CO",
    "graph theory": "math.CO",
    "graph-theory": "math.CO",
    "extremal combinatorics": "math.CO",
    "extremal graph theory": "math.CO",
    "ramsey theory": "math.CO",
    "probabilistic combinatorics": "math.CO",
    "combinatorial designs": "math.CO",
    "algebraic graph theory": "math.CO",
    "algebraic combinatorics": "math.CO",
    "additive combinatorics": "math.CO",
    "order theory": "math.CO",
    "combinatorics-on-words": "math.CO",
    "combinatorics on words": "math.CO",
    "words": "math.CO",
    "combinatorial matrices": "math.CO",
    "extremal set theory": "math.CO",
    "latin squares": "math.CO",
    "oriented matroids": "math.CO",
    "sequences": "math.CO",
    "graphs": "math.CO",
    "recreational": "math.CO",
    "recreational mathematics": "math.CO",
    "computer science": "math.CO",
    "algorithms": "math.CO",
    "discrete mathematics": "math.CO",
    "category theory": "math.CT",
    "complex variables": "math.CV",
    "complex analysis": "math.CV",
    "several complex variables": "math.CV",
    "potential theory": "math.CV",
    "differential geometry": "math.DG",
    "riemannian geometry": "math.DG",
    "riemannian-geometry": "math.DG",
    "dynamical systems": "math.DS",
    "ergodic theory": "math.DS",
    "topological entropy": "math.DS",
    "functional analysis": "math.FA",
    "operator theory": "math.FA",
    "banach spaces": "math.FA",
    "general topology": "math.GN",
    "point-set topology": "math.GN",
    "group theory": "math.GR",
    "group rings": "math.GR",
    "geometric group theory": "math.GR",
    "finite groups": "math.GR",
    "finite-groups": "math.GR",
    "geometric topology": "math.GT",
    "topology": "math.GT",
    "low-dimensional topology": "math.GT",
    "knot theory": "math.GT",
    "differential topology": "math.GT",
    "differential-topology": "math.GT",
    "3-manifolds": "math.GT",
    "4-manifolds": "math.GT",
    "information theory": "math.IT",
    "information & communication": "math.IT",
    "coding theory": "math.IT",
    "k-theory": "math.KT",
    "k-theory and homology": "math.KT",
    "homological algebra": "math.KT",
    "logic": "math.LO",
    "logic & foundations": "math.LO",
    "mathematical logic": "math.LO",
    "set theory": "math.LO",
    "set-theory": "math.LO",
    "model theory": "math.LO",
    "model-theory": "math.LO",
    "computability": "math.LO",
    "computational complexity": "math.LO",
    "automata theory": "math.LO",
    "proof theory": "math.LO",
    "metric geometry": "math.MG",
    "geometry": "math.MG",
    "discrete geometry": "math.MG",
    "discrete-geometry": "math.MG",
    "convex geometry": "math.MG",
    "convex-geometry": "math.MG",
    "convex & discrete geometry": "math.MG",
    "polytopes": "math.MG",
    "point sets": "math.MG",
    "colourings of space": "math.MG",
    "colorings of space": "math.MG",
    "cs.cg": "math.MG",
    "mathematical physics": "math.MP",
    "quantum": "math.MP",
    "quantum mechanics": "math.MP",
    "quantum information": "math.MP",
    "statistical mechanics": "math.MP",
    "gr-qc": "math.MP",
    "hep-th": "math.MP",
    "quant-ph": "math.MP",
    "numerical analysis": "math.NA",
    "iterative methods": "math.NA",
    "scientific computing": "math.NA",
    "number theory": "math.NT",
    "number-theory": "math.NT",
    "modular-arithmetic": "math.NT",
    "additive number theory": "math.NT",
    "analytic number theory": "math.NT",
    "algebraic number theory": "math.NT",
    "diophantine approximation": "math.NT",
    "elliptic curves": "math.NT",
    "elliptic-curves": "math.NT",
    "iwasawa-theory": "math.NT",
    "cryptography": "math.NT",
    "operator algebras": "math.OA",
    "c*-algebras": "math.OA",
    "von neumann algebras": "math.OA",
    "optimization": "math.OC",
    "optimization and control": "math.OC",
    "control theory": "math.OC",
    "game theory": "math.OC",
    "game theory & economics": "math.OC",
    "operations research": "math.OC",
    "probability": "math.PR",
    "probability theory": "math.PR",
    "stochastic processes": "math.PR",
    "random matrices": "math.PR",
    "quantum algebra": "math.QA",
    "quantum groups": "math.QA",
    "rings and algebras": "math.RA",
    "algebra": "math.RA",
    "general algebra": "math.RA",
    "linear algebra": "math.RA",
    "linear-algebra": "math.RA",
    "noncommutative algebra": "math.RA",
    "noncommutative-algebra": "math.RA",
    "lie algebras": "math.RA",
    "representation theory": "math.RT",
    "symplectic geometry": "math.SG",
    "contact geometry": "math.SG",
    "spectral theory": "math.SP",
    "spectral geometry": "math.SP",
    "statistics": "math.ST",
    "statistics theory": "math.ST",
    "mathematical statistics": "math.ST",
}

# 2-digit MSC subject code -> arXiv math.* category (for optional Formal Conjectures AMS metadata).
MSC_TO_ARXIV_FIELD: dict[int, str] = {
    3: "math.LO",
    5: "math.CO",
    6: "math.CO",
    8: "math.RA",
    11: "math.NT",
    12: "math.NT",
    13: "math.AC",
    14: "math.AG",
    15: "math.RA",
    16: "math.RA",
    17: "math.RA",
    18: "math.CT",
    19: "math.KT",
    20: "math.GR",
    22: "math.RT",
    26: "math.CA",
    28: "math.CA",
    30: "math.CV",
    31: "math.CV",
    32: "math.CV",
    33: "math.CA",
    34: "math.CA",
    35: "math.AP",
    37: "math.DS",
    39: "math.CA",
    40: "math.CA",
    41: "math.CA",
    42: "math.CA",
    43: "math.CA",
    44: "math.CA",
    45: "math.CA",
    46: "math.FA",
    47: "math.FA",
    49: "math.OC",
    51: "math.MG",
    52: "math.MG",
    53: "math.DG",
    54: "math.GN",
    55: "math.AT",
    57: "math.GT",
    58: "math.DG",
    60: "math.PR",
    62: "math.ST",
    65: "math.NA",
    68: "math.LO",
    70: "math.MP",
    76: "math.AP",
    78: "math.MP",
    81: "math.MP",
    82: "math.MP",
    83: "math.MP",
    90: "math.OC",
    91: "math.OC",
    93: "math.OC",
    94: "math.IT",
}

# Formal Conjectures collection area -> default arXiv math.* category when path keywords do not narrow it.
FC_AREA_DEFAULT_FIELD: dict[str, str] = {
    "OpenQuantumProblems": "math.MP",
    "Kourovka": "math.GR",
    "OptimizationConstants": "math.OC",
    "WrittenOnTheWallII": "math.CO",
    "GreensOpenProblems": "math.CO",
    "ErdosProblems": "math.NT",
    "OEIS": "math.NT",
    "LittProblems": "math.PR",
}

_FC_PATH_KEYWORD_RULES: tuple[tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"navier|stokes|pde|euler_?equation|wave|heat|schrodinger|harmonic_?map", re.I), "math.AP"),
    (re.compile(r"quantum|yang_?mills|ising|percolation|hamiltonian|boson|fermion", re.I), "math.MP"),
    (re.compile(r"riemann|goldbach|prime|collatz|twinprime|birch|swinnerton|modular_?form|zeta|abc_|diophant|elliptic|fermat|mertens|lehmer|brocard|catalan|waring|lagrange_?four|lonely_?runner", re.I), "math.NT"),
    (re.compile(r"hodge|jacobian|zariski|abelian_?variet|mordell|shafarevich|scheme|birational|algebraic_?cycle", re.I), "math.AG"),
    (re.compile(r"ramsey|hadamard|graph|chromatic|tree|clique|matching|cycle|tournament|hypergraph|matroid|latin_?square|coloring|turan|szemeredi|sidon|sumset|partition|van_?der_?waerden|rado|graceful", re.I), "math.CO"),
    (re.compile(r"kissing|packing|covering|sofa|kakeya|borsuk|hadwiger_?nelson|polytope|convex|simplex|sphere_?pack|metric_?space|isoperimetr|opaque", re.I), "math.MG"),
    (re.compile(r"knot|manifold|poincare|thurston|cobordism|braid|link_?homolog|mapping_?class|slice_?genus", re.I), "math.GT"),
    (re.compile(r"homotop|cohomolog|spectral_?sequence|steenrod|kervaire", re.I), "math.AT"),
    (re.compile(r"group|burnside|kourovka|nilpotent|solvable|sylow|thompson_?group|coxeter", re.I), "math.GR"),
    (re.compile(r"busy_?beaver|p_?vs_?np|turing|continuum|zfc|cardinal|ordinal|sat_|decidab|halting|logic", re.I), "math.LO"),
    (re.compile(r"banach|hilbert_?space|invariant_?subspace|operator_?norm|fredholm|cstar|von_?neumann", re.I), "math.FA"),
    (re.compile(r"brownian|markov|martingale|random_?walk|random_?matrix|probab|stochast|ergodic_?prob", re.I), "math.PR"),
    (re.compile(r"furstenberg|dynamical|attractor|chaos|lyapunov|ergodic|mandelbrot|julia_?set", re.I), "math.DS"),
    (re.compile(r"holomorphic|meromorphic|bieberbach|sendov|complex_?anal|bloch_?constant|landau_?constant", re.I), "math.CV"),
    (re.compile(r"symplectic|contact_?struct|arnold_?conjecture|weinstein", re.I), "math.SG"),
    (re.compile(r"curvature|geodesic|ricci|minimal_?surface|riemannian|einstein_?metric", re.I), "math.DG"),
    (re.compile(r"representation|langlands|character_?table|hecke|kazhdan|lusztig|weyl_?group", re.I), "math.RT"),
    (re.compile(r"tensor_?rank|matrix_?mult|ring|algebra|semiring|polynomial|ideal|krull|noetherian", re.I), "math.RA"),
    (re.compile(r"shannon|capacity|coding|error_?correct|entropy", re.I), "math.IT"),
    (re.compile(r"optimiz|gradient|convex_?opt|linear_?program|simplex_?method|control", re.I), "math.OC"),
)

# Canonical TruthMines.<Module> -> arXiv math.* mapping.
TRUTH_MINES_MODULE_TO_MATH_FIELD: dict[str, str] = {
    "AdjacentDivisors": "math.NT",
    "AlpernRendezvous": "math.OC",
    "BiTwistedConjugacyUpperBound": "math.GR",
    "BondyLongestCycle": "math.CO",
    "BoundedLatticeComplementGraphs": "math.CO",
    "CirculantEvenCycles": "math.CO",
    "DoubleBroomWeakSaturation": "math.CO",
    "EarIntersectingTriangulations": "math.CO",
    "FlatCoEulerianGraphs": "math.CO",
    "GaussGroupFunction": "math.NT",
    "HigherDimErdosSzekeres": "math.CO",
    "HypercubeC6Turan": "math.CO",
    "KaryLegendrePairs": "math.CO",
    "KriesellMinimallyTough": "math.CO",
    "KrzyzUniformBound": "math.CV",
    "KuperbergQuadrilateral": "math.MG",
    "LefschetzMatrixDeterminantDegree": "math.AC",
    "MatrixGeneralizedCommutator": "math.RA",
    "MetacyclicGroupDeterminants": "math.GR",
    "ModularIsomorphismVarieties": "math.GR",
    "MultiplicativeComplexity": "math.RA",
    "OddNearMdsPglCodes": "math.IT",
    "OpaqueSets": "math.MG",
    "ParitySeparatedPartitions": "math.CO",
    "PartialPetrial": "math.CO",
    "PermRootParity": "math.CO",
    "PolytopeInvariants": "math.MG",
    "PostnikovStanley": "math.CO",
    "PropertyD": "math.CO",
    "QuadraticPermutationEquivalence": "math.AC",
    "RadoBallCovering": "math.MG",
    "RadoBoundedness": "math.CO",
    "RadoDiskCovering": "math.MG",
    "RadoLatticeCovering": "math.MG",
    "RadoModular": "math.CO",
    "SphericalSoftPacking": "math.MG",
    "StochasticVotingAcyclicity": "math.OC",
    "TolerantTverberg": "math.MG",
    "TransferKrullPositiveSemirings": "math.AC",
    "VossCycles": "math.CO",
    "WeaklyZeroDivisorConnectivity": "math.AC",
}


def _clean_text(value: object) -> str:
    return re.sub(r"\s+", " ", str(value or "")).strip()


def map_area_to_math_field(area: object, *, title: str = "") -> str:
    """Deterministically map an area label, tag, or arXiv code to one of the 30 math.* codes, or ''."""
    cleaned = _clean_text(area)
    if cleaned:
        direct = normalize_arxiv_math_category(cleaned)
        if direct:
            return direct
        lower = cleaned.lower()
        if lower in AREA_TO_MATH_FIELD:
            return AREA_TO_MATH_FIELD[lower]
        # MathOverflow subject prefix tag: e.g. 'nt.number-theory', 'ag.algebraic-geometry'
        if "." in lower:
            prefix = lower.split(".", 1)[0]
            if prefix in MO_PREFIX_TO_MATH_FIELD:
                return MO_PREFIX_TO_MATH_FIELD[prefix]
        # Handle hyphenated/spaced variants
        spaced = lower.replace("-", " ").replace("_", " ")
        if spaced in AREA_TO_MATH_FIELD:
            return AREA_TO_MATH_FIELD[spaced]
        # Semicolon/comma-delimited lists: take the first mappable token
        for sep in (";", ","):
            if sep in cleaned:
                for part in cleaned.split(sep):
                    mapped = map_area_to_math_field(part)
                    if mapped:
                        return mapped

    if title:
        for pattern, field_code in _FC_PATH_KEYWORD_RULES:
            if pattern.search(title):
                return field_code
    return ""


def map_fc_target_to_math_field(
    row: Mapping[str, object],
    *,
    ams_codes: Sequence[int] = (),
) -> str:
    """Deterministically map a Formal Conjectures target row to one of the 30 math.* codes, or ''."""
    for code in ams_codes or ():
        try:
            mapped = MSC_TO_ARXIV_FIELD.get(int(code))
        except (TypeError, ValueError):
            mapped = None
        if mapped:
            return mapped

    area = _clean_text(row.get("area"))
    path_and_decl = f"{row.get('path') or ''} {row.get('declaration') or ''}"
    direct = map_area_to_math_field(area)
    if direct:
        return direct
    for pattern, field_code in _FC_PATH_KEYWORD_RULES:
        if pattern.search(path_and_decl):
            return field_code
    return FC_AREA_DEFAULT_FIELD.get(area, "")


def map_truth_mines_question_to_math_field(question: object, *, statement: str = "") -> str:
    """Deterministically map a TruthMines.<Module>.<Name> question to one of the 30 math.* codes."""
    q = _clean_text(question)
    parts = q.split(".")
    module = parts[1] if len(parts) >= 2 and parts[0] == "TruthMines" else (parts[0] if parts else "")
    if module in TRUTH_MINES_MODULE_TO_MATH_FIELD:
        return TRUTH_MINES_MODULE_TO_MATH_FIELD[module]
    for pattern, field_code in _FC_PATH_KEYWORD_RULES:
        if pattern.search(f"{module} {q} {statement}"):
            return field_code
    return ""


def classify_coverage_tier(
    *,
    total_problems: int,
    curated_count: int,
    external_open: int,
    hexagon_works: int,
) -> str:
    """Assign a deterministic coverage tier: high, medium, low, or blind_spot."""
    if curated_count >= 2 and external_open >= 20:
        return "high"
    if external_open >= 10 or curated_count >= 1:
        return "medium"
    if total_problems + hexagon_works > 0:
        return "low"
    return "blind_spot"


def count_hexagon_works_by_field(hexagon_works: Sequence[Mapping[str, object]]) -> dict[str, int]:
    """Count HexagonMath works per canonical math.* field code."""
    counts: dict[str, int] = collections.Counter()
    for work in hexagon_works or ():
        if not isinstance(work, Mapping):
            continue
        field = map_area_to_math_field(work.get("subject"))
        if not field:
            for cross in work.get("cross_list_subjects") or ():
                field = map_area_to_math_field(cross)
                if field:
                    break
        if field in ALL_MATH_ARXIV_CATEGORIES:
            counts[field] += 1
    return dict(counts)


def _split_origins(raw: object) -> set[str]:
    return {tok.strip().lower() for tok in str(raw or "").split(";") if tok.strip()}


def build_landscape_rows(
    problems_rows: Sequence[Mapping[str, object]] = (),
    *,
    hexagon_counts: Mapping[str, int] | None = None,
    previous_landscape_rows: Sequence[Mapping[str, object]] = (),
) -> list[dict[str, object]]:
    """Aggregate coverage metrics across all 30 canonical arXiv math.* fields from unified problems."""
    total_problems = collections.Counter()
    curated_count = collections.Counter()
    curated_open = collections.Counter()
    curated_bounded = collections.Counter()
    curated_claimed = collections.Counter()
    curated_settled = collections.Counter()
    tm_count = collections.Counter()
    tm_settled = collections.Counter()
    fc_open = collections.Counter()
    ext_open = collections.Counter()
    arxiv_recent = collections.Counter()
    aimpl_counts = collections.Counter()
    drift_moved = collections.Counter()

    for row in problems_rows or ():
        field = _clean_text(row.get("field"))
        if field not in ALL_MATH_ARXIV_CATEGORIES:
            continue
        tier = _clean_text(row.get("tier"))
        status = _clean_text(row.get("status"))
        attention = _clean_text(row.get("attention"))
        origins = _split_origins(row.get("origin"))

        total_problems[field] += 1

        if tier in CURATED_TIERS:
            curated_count[field] += 1
            if status == "open":
                curated_open[field] += 1
            elif status == "bounded":
                curated_bounded[field] += 1
            elif status == "claimed":
                curated_claimed[field] += 1
            elif status == "settled":
                curated_settled[field] += 1
            if _clean_text(row.get("drift")) == "moved":
                drift_moved[field] += 1

        if "truth_mines" in origins or attention == "ours":
            tm_count[field] += 1
            if status == "settled":
                tm_settled[field] += 1

        if "formal_conjectures" in origins and status == "open":
            fc_open[field] += 1

        if (origins & EXTERNAL_ORIGINS) and status == "open":
            ext_open[field] += 1

        if "arxiv" in origins:
            arxiv_recent[field] += 1

        if "aimpl" in origins:
            aimpl_counts[field] += 1

    if hexagon_counts is not None:
        resolved_hexagon = {
            code: max(0, int(hexagon_counts.get(code, 0) or 0))
            for code in ALL_MATH_ARXIV_CATEGORIES
        }
    else:
        prior_by_code = {
            _clean_text(row.get("field_code")): row
            for row in (previous_landscape_rows or ())
            if _clean_text(row.get("field_code"))
        }
        resolved_hexagon = {}
        for code in ALL_MATH_ARXIV_CATEGORIES:
            raw_val = (prior_by_code.get(code) or {}).get("hexagon_works", 0)
            try:
                resolved_hexagon[code] = max(0, int(raw_val or 0))
            except (TypeError, ValueError):
                resolved_hexagon[code] = 0

    rows: list[dict[str, object]] = []
    for code in sorted(ALL_MATH_ARXIV_CATEGORIES):
        tot = total_problems[code]
        cur = curated_count[code]
        ext = ext_open[code]
        hex_n = resolved_hexagon.get(code, 0)
        tier_label = classify_coverage_tier(
            total_problems=tot,
            curated_count=cur,
            external_open=ext,
            hexagon_works=hex_n,
        )
        rows.append(
            {
                "field_code": code,
                "field_name": ALL_MATH_ARXIV_CATEGORIES[code],
                "total_problems": tot,
                "curated_count": cur,
                "curated_open": curated_open[code],
                "curated_bounded": curated_bounded[code],
                "curated_claimed": curated_claimed[code],
                "curated_settled": curated_settled[code],
                "truth_mines_count": tm_count[code],
                "truth_mines_settled": tm_settled[code],
                "formal_conjectures_open": fc_open[code],
                "external_open": ext,
                "arxiv_recent": arxiv_recent[code],
                "aimpl_lists": aimpl_counts[code],
                "hexagon_works": hex_n,
                "drift_moved": drift_moved[code],
                "coverage_tier": tier_label,
            }
        )
    return rows


def write_landscape_csv(path: Path, rows: Sequence[Mapping[str, object]]) -> None:
    """Atomically write frontier-map/data/landscape.csv."""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent / f".{path.name}.tmp.{os.getpid()}"
    try:
        with tmp.open("w", newline="", encoding="utf-8") as handle:
            writer = csv.DictWriter(handle, list(LANDSCAPE_FIELDS), lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
        os.replace(tmp, path)
    finally:
        if tmp.exists():
            tmp.unlink()
