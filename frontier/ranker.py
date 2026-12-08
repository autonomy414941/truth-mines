from collections import defaultdict
from collections.abc import Iterable
from dataclasses import dataclass
from functools import cache


@dataclass(frozen=True)
class Literal:
    statement: str
    holds: bool = True

    def negated(self) -> "Literal":
        return Literal(self.statement, not self.holds)


@dataclass(frozen=True)
class Evidence:
    literal: Literal
    source: str

    def __post_init__(self) -> None:
        if not isinstance(self.source, str) or not self.source.strip():
            raise ValueError("Evidence requires a source")


@dataclass(frozen=True)
class Question:
    name: str
    routes: tuple[frozenset[Literal], ...]
    refutation: Literal | None = None


@dataclass(frozen=True)
class Investigation:
    name: str
    seeks: Literal
    effort: int
    requires: frozenset[Literal] = frozenset()

    def __post_init__(self) -> None:
        if type(self.effort) is not int or self.effort <= 0:
            raise ValueError("Investigation effort must be a positive integer")


@dataclass(frozen=True)
class RouteStatus:
    missing: frozenset[Literal]
    evidence: tuple[Evidence, ...]


@dataclass(frozen=True)
class QuestionStatus:
    question: Question
    viable_routes: tuple[RouteStatus, ...]
    refutations: tuple[Evidence, ...] = ()

    @property
    def supported(self) -> bool:
        return not self.refuted and any(not route.missing for route in self.viable_routes)

    @property
    def refuted(self) -> bool:
        return bool(self.refutations)


@dataclass(frozen=True)
class Candidate:
    investigation: Investigation
    advances: tuple[str, ...]
    would_complete: tuple[str, ...]


@dataclass(frozen=True)
class Frontier:
    questions: tuple[QuestionStatus, ...]
    candidates: tuple[Candidate, ...]


def _is_consistent(facts: frozenset[Literal], refuted: frozenset[Literal]) -> bool:
    return facts.isdisjoint(refuted) and all(fact.negated() not in facts for fact in facts)


def _route_requirements(
    missing: frozenset[Literal],
    prerequisites: dict[Literal, set[frozenset[Literal]]],
    refuted: frozenset[Literal],
) -> set[Literal]:
    def combine(
        targets: frozenset[Literal], fixed: frozenset[Literal], path: frozenset[Literal]
    ) -> set[frozenset[Literal]]:
        plans = {fixed | targets}
        for target in targets:
            plans = {
                plan | expansion
                for plan in plans
                for expansion in expand(target, path)
                if _is_consistent(plan | expansion, refuted)
            }
            if not plans:
                break
        return plans

    @cache
    def expand(
        target: Literal, path: frozenset[Literal]
    ) -> frozenset[frozenset[Literal]]:
        if target in path:
            return frozenset()
        return frozenset(
            plan
            for requires in prerequisites.get(target, (frozenset(),))
            for plan in combine(requires, frozenset({target}), path | {target})
        )

    return set().union(*combine(missing, frozenset(), frozenset()))


def rank_investigations(
    questions: Iterable[Question],
    investigations: Iterable[Investigation],
    evidence: Iterable[Evidence] = (),
    attempted: Iterable[str] = (),
) -> Frontier:
    """Rank investigations against the currently verified evidence."""
    questions = tuple(questions)
    investigations = tuple(investigations)
    if len({question.name for question in questions}) != len(questions):
        raise ValueError("Question names must be unique")
    investigation_names = {investigation.name for investigation in investigations}
    if len(investigation_names) != len(investigations):
        raise ValueError("Investigation names must be unique")

    sources: dict[Literal, set[Evidence]] = defaultdict(set)
    for item in evidence:
        if item.literal.negated() in sources:
            raise ValueError(f"Conflicting evidence for {item.literal.statement}")
        sources[item.literal].add(item)

    known = frozenset(sources)
    refuted = frozenset(literal.negated() for literal in known)
    attempted_names = (attempted,) if isinstance(attempted, str) else tuple(attempted)
    if any(not isinstance(name, str) for name in attempted_names):
        raise ValueError("Attempted investigations must be named")
    tried = frozenset(attempted_names)
    if unknown := tried - investigation_names:
        raise ValueError(f"Unknown attempted investigations: {', '.join(sorted(unknown))}")
    unresolved = tuple(
        investigation
        for investigation in investigations
        if investigation.name not in tried
        and investigation.seeks not in known
        and _is_consistent(investigation.requires | {investigation.seeks}, refuted)
        and investigation.seeks not in investigation.requires
    )
    prerequisites: dict[Literal, set[frozenset[Literal]]] = defaultdict(set)
    for investigation in unresolved:
        prerequisites[investigation.seeks].add(investigation.requires - known)

    statuses = []
    advances: dict[Literal, set[str]] = defaultdict(set)
    would_complete: dict[Literal, set[str]] = defaultdict(set)

    for question in questions:
        viable_routes = tuple(
            RouteStatus(
                missing=route - known,
                evidence=tuple(
                    item
                    for literal in sorted(route & known, key=lambda fact: fact.statement)
                    for item in sorted(sources[literal], key=lambda record: record.source)
                ),
            )
            for route in question.routes
            if route and _is_consistent(route, refuted)
        )
        refutations = ()
        if question.refutation is not None:
            refutations = tuple(
                sorted(sources.get(question.refutation, ()), key=lambda item: item.source)
            )
        status = QuestionStatus(question, viable_routes, refutations)
        statuses.append(status)
        if status.supported or status.refuted:
            continue

        obligations = {route.missing for route in viable_routes}
        if question.refutation is not None and question.refutation not in refuted:
            obligations.add(frozenset({question.refutation}))
        for missing in obligations:
            if any(other < missing for other in obligations):
                continue
            requirements = _route_requirements(missing, prerequisites, refuted)
            for literal in requirements:
                advances[literal].add(question.name)
            if requirements and len(missing) == 1:
                (last_requirement,) = missing
                would_complete[last_requirement].add(question.name)

    candidates = []
    for investigation in unresolved:
        if not investigation.requires <= known:
            continue
        affected = advances.get(investigation.seeks)
        if affected:
            candidates.append(
                Candidate(
                    investigation=investigation,
                    advances=tuple(sorted(affected)),
                    would_complete=tuple(sorted(would_complete.get(investigation.seeks, ()))),
                )
            )

    candidates.sort(
        key=lambda candidate: (
            -len(candidate.would_complete),
            -len(candidate.advances),
            candidate.investigation.effort,
            candidate.investigation.name,
        )
    )
    return Frontier(tuple(statuses), tuple(candidates))
