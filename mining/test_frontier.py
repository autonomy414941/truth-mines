import unittest

from mining.frontier import Evidence, Investigation, Literal, Question, rank_investigations


class FrontierTest(unittest.TestCase):
    def test_verified_bound_removes_an_incompatible_route(self):
        bound = Literal("every projection has a six-gate quadratic circuit")
        smaller_gap = Literal("a projection has a smaller gap")
        question = Question("projection-gap", (frozenset({bound.negated()}), frozenset({smaller_gap})))
        investigations = (
            Investigation("find-seven-gate-lower-bound", bound.negated(), 1),
            Investigation("find-smaller-gap", smaller_gap, 2),
        )

        before = rank_investigations((question,), investigations)
        self.assertEqual(before.candidates[0].investigation.name, "find-seven-gate-lower-bound")

        after = rank_investigations((question,), investigations, (Evidence(bound, "checked circuits"),))
        self.assertEqual(
            tuple(candidate.investigation.name for candidate in after.candidates),
            ("find-smaller-gap",),
        )
        self.assertFalse(after.questions[0].supported)

    def test_bounded_attempt_leaves_other_methods_available(self):
        witness = Literal("a five-gate circuit exists")
        question = Question("find-five-gate-circuit", (frozenset({witness}),))
        enumeration = Investigation("bounded-enumeration", witness, 1)
        synthesis = Investigation("symbolic-synthesis", witness, 2)

        after = rank_investigations(
            (question,), (enumeration, synthesis), attempted=enumeration.name
        )
        self.assertEqual(tuple(item.investigation for item in after.candidates), (synthesis,))
        self.assertFalse(after.questions[0].supported)

    def test_verified_witness_promotes_the_corresponding_lower_bound(self):
        first_witness = Literal("the first projection admits five general gates")
        first_bound = Literal("the first projection needs six quadratic gates")
        other_witness = Literal("the other projection admits five general gates")
        other_bound = Literal("the other projection needs six quadratic gates")
        question = Question(
            "find-a-gap",
            (frozenset({first_witness, first_bound}), frozenset({other_witness, other_bound})),
        )
        lower_bound = Investigation("certify-first-lower-bound", first_bound, 3)
        cheap_search = Investigation("look-for-other-witness", other_witness, 1)
        investigations = (lower_bound, cheap_search)
        before = rank_investigations((question,), investigations)
        self.assertEqual(before.candidates[0].investigation, cheap_search)

        witness_proof = Evidence(first_witness, "checked witness circuit")
        after = rank_investigations((question,), investigations, (witness_proof,))
        self.assertEqual(after.candidates[0].investigation, lower_bound)
        self.assertEqual(after.candidates[0].would_complete, (question.name,))
        self.assertEqual(after.questions[0].viable_routes[0].evidence, (witness_proof,))

    def test_shared_evidence_supports_multiple_questions(self):
        lemma = Literal("the reusable lemma holds")
        questions = (
            Question("classify-obstructions", (frozenset({lemma}), frozenset({lemma}))),
            Question("bound-the-construction", (frozenset({lemma}),)),
        )
        proof = Investigation("prove-reusable-lemma", lemma, 3)
        before = rank_investigations(questions, (proof,))
        self.assertEqual(
            before.candidates[0].would_complete,
            ("bound-the-construction", "classify-obstructions"),
        )

        result = Evidence(lemma, "checked reusable lemma")
        after = rank_investigations(questions, (proof,), (result,))
        self.assertEqual(after.candidates, ())
        self.assertTrue(all(question.supported for question in after.questions))

    def test_investigation_waits_for_its_prerequisite(self):
        lemma = Literal("the search reduction is valid")
        claim = Literal("the reduced search has a witness")
        question = Question("find-a-witness", (frozenset({claim}),))
        search = Investigation("search-reduced-space", claim, 1, frozenset({lemma}))
        before = rank_investigations((question,), (search,))
        self.assertEqual(before.candidates, ())

        after = rank_investigations((question,), (search,), (Evidence(lemma, "reduction proof"),))
        self.assertEqual(after.candidates[0].investigation, search)

    def test_prioritizes_a_chain_of_prerequisites(self):
        lemma = Literal("the search reduction is valid")
        invariant = Literal("the reduction preserves the target space")
        claim = Literal("the reduced search has a witness")
        question = Question("find-a-witness", (frozenset({claim}),))
        search = Investigation("search-reduced-space", claim, 1, frozenset({lemma}))
        reduction = Investigation("prove-reduction", lemma, 2, frozenset({invariant}))
        preservation = Investigation("prove-preservation", invariant, 3)
        methods = (search, reduction, preservation)

        first = rank_investigations((question,), methods)
        self.assertEqual(first.candidates[0].investigation, preservation)
        self.assertEqual(first.candidates[0].advances, (question.name,))
        invariant_proof = Evidence(invariant, "preservation proof")

        second = rank_investigations((question,), methods, (invariant_proof,))
        self.assertEqual(second.candidates[0].investigation, reduction)
        self.assertEqual(second.candidates[0].would_complete, ())

        lemma_proof = Evidence(lemma, "reduction proof")
        third = rank_investigations((question,), methods, (invariant_proof, lemma_proof))
        self.assertEqual(third.candidates[0].investigation, search)
        self.assertEqual(third.candidates[0].would_complete, (question.name,))

    def test_prerequisite_respects_the_other_obligations_of_the_route(self):
        claim = Literal("the reduced search has a witness")
        reduction = Literal("the reduction is valid")
        find_witness = Question("find-a-witness", (frozenset({claim, reduction}),))
        rule_out_reduction = Question("rule-out-reduction", (frozenset({reduction.negated()}),))
        methods = (
            Investigation("search-without-reduction", claim, 1, frozenset({reduction.negated()})),
            Investigation("search-with-reduction", claim, 1, frozenset({reduction})),
            Investigation("prove-reduction", reduction, 2),
            Investigation("refute-reduction", reduction.negated(), 1),
        )

        frontier = rank_investigations((find_witness, rule_out_reduction), methods)

        self.assertEqual(
            {item.investigation.name: item.advances for item in frontier.candidates},
            {
                "prove-reduction": (find_witness.name,),
                "refute-reduction": (rule_out_reduction.name,),
            },
        )

    def test_prerequisite_chain_respects_its_original_goal(self):
        claim = Literal("the circuit has a smaller representation")
        reduction = Literal("the inductive reduction applies")
        construction = Literal("the direct construction works")
        question = Question("find-smaller-representation", (frozenset({claim}),))
        prove_construction = Investigation("certify-construction", construction, 3)
        methods = (
            Investigation("reduce-circuit", claim, 1, frozenset({reduction})),
            Investigation("derive-reduction", reduction, 1, frozenset({claim.negated()})),
            Investigation("rule-out-smaller-circuit", claim.negated(), 1),
            Investigation("use-direct-construction", claim, 2, frozenset({construction})),
            prove_construction,
        )

        frontier = rank_investigations((question,), methods)

        self.assertEqual(
            tuple(item.investigation.name for item in frontier.candidates),
            (prove_construction.name,),
        )

    def test_prerequisites_of_one_method_remain_compatible(self):
        witness = Literal("the search has a witness")
        lemma = Literal("the search reduction is sound")
        condition = Literal("the circuit satisfies the search constraint")
        question = Question("find-a-witness", (frozenset({witness}),))
        check_constraint = Investigation("check-constraint", condition, 2)
        methods = (
            Investigation("search-reduced-space", witness, 1, frozenset({lemma, condition})),
            Investigation("prove-reduction", lemma, 1, frozenset({condition.negated()})),
            Investigation("find-constraint-violation", condition.negated(), 1),
            check_constraint,
        )

        frontier = rank_investigations((question,), methods)

        self.assertEqual(frontier.candidates, ())

        compatible = Investigation("derive-from-constraint", lemma, 2, frozenset({condition}))
        alternate = rank_investigations((question,), (*methods, compatible))
        self.assertEqual(
            tuple(item.investigation for item in alternate.candidates), (check_constraint,)
        )

    def test_prerequisites_across_sibling_methods_must_be_compatible(self):
        first_clause = Literal("Example.FirstClause")
        second_clause = Literal("Example.SecondClause")
        shared = Literal("Example.Shared")
        question = Question("prove-both-clauses", (frozenset({first_clause, second_clause}),))
        prove_shared = Investigation("prove-shared", shared, 1)
        methods = (
            Investigation("derive-first", first_clause, 2, frozenset({shared})),
            Investigation("derive-second", second_clause, 2, frozenset({shared.negated()})),
            prove_shared,
            Investigation("refute-shared", shared.negated(), 1),
        )

        frontier = rank_investigations((question,), methods)
        self.assertEqual(frontier.candidates, ())

        alternate = Investigation("derive-second-differently", second_clause, 4, frozenset({shared}))
        frontier = rank_investigations((question,), (*methods, alternate))
        self.assertEqual(tuple(item.investigation for item in frontier.candidates), (prove_shared,))

    def test_a_bounded_attempt_keeps_a_ready_alternative_to_circular_methods(self):
        left = Literal("the first reduction applies")
        right = Literal("the second reduction applies")
        question = Question("justify-a-reduction", (frozenset({left}),))
        methods = (
            Investigation("reduce-via-second", left, 1, frozenset({right})),
            Investigation("reduce-via-first", right, 1, frozenset({left})),
            Investigation("try-shortcut", left, 1),
            Investigation("prove-directly", left, 3),
        )
        after = rank_investigations((question,), methods, attempted=("try-shortcut",))
        self.assertEqual(tuple(candidate.investigation for candidate in after.candidates), methods[-1:])

    def test_a_route_needs_a_fact_before_it_can_support_a_question(self):
        claim = Literal("a witness exists")
        question = Question("find-a-witness", (frozenset(), frozenset({claim})))
        search = Investigation("search-for-witness", claim, 1)
        frontier = rank_investigations((question,), (search,))
        self.assertFalse(frontier.questions[0].supported)
        self.assertEqual(frontier.candidates[0].investigation, search)

    def test_uses_unambiguous_question_and_investigation_names(self):
        claim = Literal("a witness exists")
        question = Question("find-witness", (frozenset({claim}),))
        attempt = Investigation("enumerate", claim, 1)
        with self.assertRaisesRegex(ValueError, "Question names must be unique"):
            rank_investigations((question, question), (attempt,))
        with self.assertRaisesRegex(ValueError, "Investigation names must be unique"):
            rank_investigations((question,), (attempt, attempt))

    def test_circular_method_does_not_advance_its_own_prerequisites(self):
        goal = Literal("Example.Goal")
        prerequisite = Literal("Example.Prerequisite")
        extra = Literal("Example.Extra")
        question = Question("prove-goal", (frozenset({goal}),))
        methods = (
            Investigation("prove-goal", goal, 4, frozenset({prerequisite, extra})),
            Investigation("prove-prerequisite", prerequisite, 2, frozenset({goal})),
            Investigation("prove-extra", extra, 1),
        )

        frontier = rank_investigations((question,), methods)
        self.assertEqual(frontier.candidates, ())

    def test_requires_positive_integer_effort_before_ranking(self):
        claim = Literal("a witness exists")
        for effort in (0, -1, float("nan")):
            with self.subTest(effort=effort):
                with self.assertRaisesRegex(ValueError, "effort must be a positive integer"):
                    Investigation("enumerate", claim, effort)

    def test_retains_distinct_sources_when_a_verified_result_is_seen_again(self):
        claim = Literal("a witness exists")
        question = Question("find-witness", (frozenset({claim}),))
        original = Evidence(claim, "original proof")
        cross_check = Evidence(claim, "cross-check")
        first = rank_investigations((question,), (), (original, cross_check, original))
        second = rank_investigations((question,), (), (cross_check, original))
        self.assertEqual(first, second)
        self.assertEqual(
            first.questions[0].viable_routes[0].evidence,
            (cross_check, original),
        )

    def test_reports_an_unknown_attempted_investigation(self):
        claim = Literal("Example.Claim")
        investigation = Investigation("look-for-witness", claim, 1)
        with self.assertRaises(ValueError):
            rank_investigations((), (investigation,), attempted=("look-for-witnesss",))

    def test_evidence_must_name_its_source(self):
        for source in ("", " \t"):
            with self.subTest(source=source), self.assertRaises(ValueError):
                Evidence(Literal("Example.Claim"), source)

    def test_ranks_obligations_of_routes_that_can_advance_the_question(self):
        construction = Literal("a circuit witness exists")
        alternate = Literal("an indirect existence proof holds")
        detail = Literal("a second circuit representation exists")
        question = Question(
            "establish-existence",
            (
                frozenset({construction}),
                frozenset({construction, detail}),
                frozenset({alternate}),
            ),
        )
        investigations = (
            Investigation("find-second-representation", detail, 1),
            Investigation("find-circuit", construction, 2),
            Investigation("prove-existence-indirectly", alternate, 3),
        )

        frontier = rank_investigations((question,), investigations)
        self.assertEqual(
            tuple(candidate.investigation for candidate in frontier.candidates),
            investigations[1:],
        )

    def test_contradictory_route_leaves_a_consistent_route_available(self):
        claim = Literal("a circuit witness exists")
        bound = Literal("a lower bound decides existence")
        question = Question(
            "classify-the-circuit",
            (frozenset({claim, claim.negated()}), frozenset({bound})),
        )
        prove_bound = Investigation("prove-bound", bound, 2)
        investigations = (Investigation("find-witness", claim, 1), prove_bound)

        frontier = rank_investigations((question,), investigations)
        self.assertEqual(len(frontier.questions[0].viable_routes), 1)
        self.assertEqual(tuple(candidate.investigation for candidate in frontier.candidates), (prove_bound,))

    def test_conflicting_verified_evidence_stops_ranking(self):
        claim = Literal("a witness exists")
        evidence = (Evidence(claim, "proof of existence"), Evidence(claim.negated(), "refutation"))
        with self.assertRaises(ValueError):
            rank_investigations((), (), evidence)

    def test_ranks_by_questions_advanced_then_effort_and_name(self):
        shared = Literal("Example.Shared")
        separate = Literal("Example.Separate")
        left = Literal("Example.Left")
        right = Literal("Example.Right")
        questions = (
            Question("left", (frozenset({shared, left}),)),
            Question("right", (frozenset({shared, right}),)),
            Question("separate", (frozenset({separate, right}),)),
        )
        methods = (
            Investigation("small-search", separate, 1),
            Investigation("z-search", shared, 2),
            Investigation("a-search", shared, 2),
        )

        frontier = rank_investigations(questions, methods)
        self.assertEqual(
            tuple(item.investigation for item in frontier.candidates),
            (methods[2], methods[1], methods[0]),
        )
        self.assertEqual(frontier.candidates[0].advances, ("left", "right"))
        self.assertEqual(frontier.candidates[0].would_complete, ())


if __name__ == "__main__":
    unittest.main()
