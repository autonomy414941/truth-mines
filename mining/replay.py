from mining.frontier import Evidence, Investigation, Literal, Question, rank_investigations


UPPER_BOUND = Literal(
    "each four-dimensional output projection of Obuchi's map needs at most six quadratic AND gates"
)
FIRST_GENERAL = Literal(
    "the first seven-input quadratic map has an unrestricted circuit with at most five AND gates"
)
SECOND_GENERAL = Literal(
    "the second seven-input quadratic map has an unrestricted circuit with at most five AND gates"
)
FIRST_QUADRATIC = Literal("the first seven-input quadratic map needs at least six quadratic AND gates")
SECOND_QUADRATIC = Literal("the second seven-input quadratic map needs at least six quadratic AND gates")

ORIGINAL_GAP = Question(
    "find-a-projection-that-needs-at-least-seven-quadratic-gates",
    (frozenset({UPPER_BOUND.negated()}),),
)
SMALLER_GAP = Question(
    "find-a-five-gate-gap-on-seven-inputs",
    (
        frozenset({FIRST_GENERAL, FIRST_QUADRATIC}),
        frozenset({SECOND_GENERAL, SECOND_QUADRATIC}),
    ),
)
SECOND_GAP = Question(
    "check-whether-the-second-seven-input-map-also-separates",
    (frozenset({SECOND_GENERAL, SECOND_QUADRATIC}),),
)

INVESTIGATIONS = (
    Investigation("prove-seven-necessary", UPPER_BOUND.negated(), 1),
    Investigation("enumerate-first-circuit", FIRST_GENERAL, 1),
    Investigation("synthesize-first-circuit", FIRST_GENERAL, 2),
    Investigation("try-second-circuit", SECOND_GENERAL, 3),
    Investigation("certify-first-quadratic-bound", FIRST_QUADRATIC, 4),
    Investigation("certify-second-quadratic-bound", SECOND_QUADRATIC, 4),
)
ARCHIVED_BOUND = Evidence(
    UPPER_BOUND,
    "678b9f2880a90d33f391ec5ce6f350c5b2144f49:"
    "experiments/output-projections/ProjectionCertificate.lean#projectionCertificateIsValid",
)
SIMULATED_WITNESS = Evidence(FIRST_GENERAL, "hypothetical five-gate witness")
SIMULATED_LOWER_BOUND = Evidence(FIRST_QUADRATIC, "hypothetical quadratic lower-bound proof")


def show(label, questions, evidence=(), attempted=()):
    frontier = rank_investigations(questions, INVESTIGATIONS, evidence, attempted)
    print(label)
    for status in frontier.questions:
        if status.supported:
            route = next(route for route in status.viable_routes if not route.missing)
            print(f"  Supported   {status.question.name}")
            for item in route.evidence:
                print(f"    {item.source}")
        elif not status.viable_routes:
            print(f"  No known route  {status.question.name}")

    if frontier.candidates:
        cheapest = min(
            frontier.candidates,
            key=lambda candidate: (candidate.investigation.effort, candidate.investigation.name),
        )
        first = frontier.candidates[0]
        print(f"  Least effort  {cheapest.investigation.name}")
        print(f"  Proof route   {first.investigation.name}")
        for name in first.would_complete:
            print(f"    Could complete {name}")
    else:
        print("  No investigation ready")
    return frontier


def main():
    questions = (ORIGINAL_GAP, SMALLER_GAP)
    show("Before reading the archived result", questions)
    print(f"Archived upper bound from {ARCHIVED_BOUND.source}")
    show("After reading the archived result", questions, (ARCHIVED_BOUND,))

    tried = ("enumerate-first-circuit",)
    show("Simulated bounded search ends without a witness", questions, (ARCHIVED_BOUND,), tried)

    evidence = (ARCHIVED_BOUND, SIMULATED_WITNESS)
    show("Simulated five-gate witness for the first seven-input map", questions, evidence, tried)

    evidence += (SIMULATED_LOWER_BOUND,)
    frontier = show("Simulated proof of the matching quadratic lower bound", questions, evidence, tried)
    if any(status.question == SMALLER_GAP and status.supported for status in frontier.questions):
        show("Simulated follow-up on the second seven-input map", (*questions, SECOND_GAP), evidence, tried)


if __name__ == "__main__":
    main()
