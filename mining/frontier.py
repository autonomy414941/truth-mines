from collections import defaultdict
from collections.abc import Iterable
from dataclasses import dataclass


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


@dataclass(frozen=True)
class Question:
    name: str
    routes: tuple[frozenset[Literal], ...]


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

    @property
    def supported(self) -> bool:
        return any(not route.missing for route in self.viable_routes)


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
    reachable = set(missing)
    pending = [(literal, missing) for literal in missing]
    seen = set(pending)
    while pending:
        target, required = pending.pop()
        for requirements in prerequisites.get(target, ()):
            extra = requirements - required
            if not extra:
                continue
            combined = required | extra
            if not _is_consistent(combined, refuted):
                continue
            for literal in extra:
                state = (literal, combined)
                if state not in seen:
                    seen.add(state)
                    pending.append(state)
                    reachable.add(literal)
    return reachable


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
    if len({investigation.name for investigation in investigations}) != len(investigations):
        raise ValueError("Investigation names must be unique")

    sources: dict[Literal, set[Evidence]] = defaultdict(set)
    for item in evidence:
        if item.literal.negated() in sources:
            raise ValueError(f"Conflicting evidence for {item.literal.statement}")
        sources[item.literal].add(item)

    known = frozenset(sources)
    refuted = frozenset(literal.negated() for literal in known)
    tried = frozenset((attempted,) if isinstance(attempted, str) else attempted)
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
        status = QuestionStatus(question, viable_routes)
        statuses.append(status)
        if status.supported:
            continue

        obligations = {route.missing for route in viable_routes}
        for missing in obligations:
            if any(other < missing for other in obligations):
                continue
            for literal in _route_requirements(missing, prerequisites, refuted):
                advances[literal].add(question.name)
            if len(missing) == 1:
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
