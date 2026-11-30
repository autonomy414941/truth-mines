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
            (question,), (enumeration, synthesis), attempted=(enumeration.name,)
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


if __name__ == "__main__":
    unittest.main()
