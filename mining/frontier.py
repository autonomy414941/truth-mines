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


def rank_investigations(
    questions: Iterable[Question],
    investigations: Iterable[Investigation],
    evidence: Iterable[Evidence] = (),
    attempted: Iterable[str] = (),
) -> Frontier:
    """Rank investigations against the currently verified evidence."""
    sources: dict[Literal, list[Evidence]] = defaultdict(list)
    for item in evidence:
        if item.literal.negated() in sources:
            raise ValueError(f"Conflicting evidence for {item.literal.statement}")
        sources[item.literal].append(item)

    known = frozenset(sources)
    refuted = frozenset(literal.negated() for literal in known)
    tried = frozenset(attempted)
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
                    for item in sources[literal]
                ),
            )
            for route in question.routes
            if route.isdisjoint(refuted) and all(fact.negated() not in route for fact in route)
        )
        status = QuestionStatus(question, viable_routes)
        statuses.append(status)
        if status.supported:
            continue

        obligations = {route.missing for route in viable_routes}
        for missing in obligations:
            if any(other < missing for other in obligations):
                continue
            for literal in missing:
                advances[literal].add(question.name)
            if len(missing) == 1:
                (last_requirement,) = missing
                would_complete[last_requirement].add(question.name)

    candidates = []
    for investigation in investigations:
        if investigation.name in tried or not investigation.requires <= known:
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
