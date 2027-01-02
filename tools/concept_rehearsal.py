"""Manual rehearsal of the concept contract, independent of production checks."""

from graphlib import CycleError
import unittest

from concept_contract import Edge, check_pointers, validate_graph


A = "TruthMines.Analysis.WeightedVariance"
B = "TruthMines.Probability.MomentBound"
AS, AP, AT = A + ".Statement", A + ".Proof.Centering", A + ".Theorem"
BS, BT = B + ".Statement", B + ".Theorem"
CORE, OLD = "TruthMines.Core.Analysis.Basic", "TruthMines.Results.Old.Statement"
CLAIM = A + ".Claim.eq_weighted_mean_of_sq_eq"


def fixture() -> dict[str, list[Edge]]:
    return {
        AS: [Edge("Mathlib.Data.Nat.Basic", True)],
        AP: [Edge(AS, True)],
        AT: [Edge(AS, True), Edge(AP)],
        BS: [],
        BT: [Edge(BS, True), Edge(AT)],
        CORE: [],
        OLD: [Edge(CORE, True)],
    }


class Contract(unittest.TestCase):
    def test_elementary_instance_with_private_bridge(self):
        validate_graph(fixture())

    def test_upstream_vocabulary(self):
        graph = fixture()
        graph[BS].append(Edge(AS, True))
        validate_graph(graph)

    def test_forbidden_edges(self):
        for src, edge in [
            (AS, Edge(AP)), (BS, Edge(AT, True)), (BS, Edge(AP)),
            (BT, Edge(AP)), (AT, Edge(AP, True)), (BT, Edge(AT, True)),
            (AP, Edge(AT)), (AP, Edge(CORE)), (BS, Edge(OLD, True)),
            (CORE, Edge(AS)), (OLD, Edge(AP)), (AS, Edge("Mathlib")),
            (AP, Edge("landmarks.example")), (OLD, Edge("TruthMines.Missing.File")),
        ]:
            with self.subTest(src=src, edge=edge), self.assertRaises(ValueError):
                graph = fixture()
                graph[src].append(edge)
                validate_graph(graph)

    def test_foreign_helper_through_local_helper(self):
        graph = fixture()
        local = B + ".Proof.Local"
        graph[BT].append(Edge(local))
        graph[local] = [Edge(AP)]
        with self.assertRaisesRegex(ValueError, "Disallowed"):
            validate_graph(graph)

    def test_no_gateway_or_no_public_import(self):
        for edges in [None, [], [Edge(AS)]]:
            graph = fixture()
            if edges is None:
                del graph[BT]
            else:
                graph[BT] = edges
            with self.subTest(edges=edges), self.assertRaisesRegex(ValueError, "Missing gateway"):
                validate_graph(graph)

    def test_orphan_and_invalid_paths(self):
        for name in [A + ".Proof.Orphan", A + ".Solution", A + ".Proof", A + ".Statement.Sub"]:
            with self.subTest(name=name), self.assertRaises(ValueError):
                validate_graph({**fixture(), name: []})

    def test_cycle_among_files(self):
        graph = fixture()
        other = A + ".Proof.More"
        graph[AP].append(Edge(other))
        graph[other] = [Edge(AP)]
        with self.assertRaises(CycleError):
            validate_graph(graph)

    def test_cycle_only_after_contracting_owners(self):
        graph = fixture()
        graph[AP].append(Edge(BS))
        with self.assertRaises(CycleError):
            validate_graph(graph)

    def test_landmark_targets(self):
        graph = fixture()
        validate_graph(graph)
        check_pointers(graph, {AS: {CLAIM}}, [(AS, CLAIM)], [AP])

    def test_unknown_duplicate_and_wrong_owner_targets(self):
        graph = fixture()
        validate_graph(graph)
        b_claim = B + ".Claim.bound"
        for questions, methods in [
            ([], []), ([(AS, CLAIM)] * 2, []), ([(AS, CLAIM)], [AP, AP]),
            ([(AT, CLAIM)], []), ([(AS, CLAIM + "_old")], []),
            ([(BS, b_claim)], [AP]), ([(AS, CLAIM)], [AT]),
            ([(AS, CLAIM)], [A + ".Proof.Gone"]),
        ]:
            with self.subTest(questions=questions, methods=methods), self.assertRaises(ValueError):
                check_pointers(graph, {AS: {CLAIM}, BS: {b_claim}}, questions, methods)


if __name__ == "__main__":
    unittest.main()
