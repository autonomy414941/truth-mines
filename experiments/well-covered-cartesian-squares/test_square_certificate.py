import pytest

from square_certificate import (
    certificate,
    colouring_set,
    degree_two_certificate,
    is_cluster_graph,
    is_maximal_independent,
    lemma_configurations,
    maximal_independent_sets,
    pendant_certificate,
    twin_certificate,
)
from verify_small_graphs import (
    check,
    check_lemmas,
    complete_product_is_well_covered,
    component_orders,
    from_graph6,
    labelled_graphs,
    main,
    square_is_well_covered,
)


def graph(order, edges):
    adj = [0] * order
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return adj


def cycle(order):
    return graph(order, [(i, (i + 1) % order) for i in range(order)])


def path(order):
    return graph(order, [(i, i + 1) for i in range(order - 1)])


def complete(order):
    return graph(order, [(i, j) for j in range(order) for i in range(j)])


def complete_bipartite(a, b):
    return graph(a + b, [(i, a + j) for i in range(a) for j in range(b)])


def full(adj):
    return (1 << len(adj)) - 1


PAW = graph(4, [(0, 1), (1, 2), (0, 2), (0, 3)])
WHEEL = graph(5, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 4), (2, 4), (3, 4)])


def test_cluster_graphs_have_no_certificate():
    assert certificate(complete(4)) is None
    assert certificate(graph(5, [(0, 1), (2, 3), (3, 4), (2, 4)])) is None
    assert certificate(graph(3, [])) is None


def test_is_cluster_graph_detects_an_induced_path():
    assert is_cluster_graph(complete(3), 0b111)
    assert not is_cluster_graph(path(3), 0b111)
    assert is_cluster_graph(path(3), 0b011)


def test_maximal_independent_sets_of_the_four_cycle():
    assert sorted(maximal_independent_sets(cycle(4), 0b1111)) == [0b0101, 0b1010]


@pytest.mark.parametrize(
    "adj, step",
    [
        (path(3), "pendant vertex"),
        (PAW, "pendant vertex"),
        (cycle(4), "twin vertices"),
        (complete_bipartite(3, 3), "twin vertices"),
        (cycle(5), "two adjacent vertices of degree two"),
        (cycle(7), "two adjacent vertices of degree two"),
        (WHEEL, "smaller graph"),
    ],
)
def test_certificate_gives_two_maximal_independent_sets_of_different_sizes(adj, step):
    first, second, used = certificate(adj)
    assert used == step
    assert len(first) != len(second)
    assert is_maximal_independent(adj, full(adj), first)
    assert is_maximal_independent(adj, full(adj), second)


def test_is_maximal_independent_rejects_wrong_sets():
    adj = path(3)
    assert is_maximal_independent(adj, 0b111, {(0, 0), (0, 2), (1, 1), (2, 0), (2, 2)})
    assert not is_maximal_independent(adj, 0b111, {(0, 0), (0, 2), (2, 0), (2, 2)})
    assert not is_maximal_independent(adj, 0b111, {(0, 0), (0, 1), (1, 1), (2, 0), (2, 2)})
    assert not is_maximal_independent(adj, 0b011, {(0, 0), (2, 2)})


def test_pendant_sets_for_a_triangle_with_a_pendant_vertex():
    smaller, larger = pendant_certificate(PAW, 0b1111, 3, 0, 1)
    assert (len(smaller), len(larger)) == (4, 6)
    assert is_maximal_independent(PAW, 0b1111, smaller)
    assert is_maximal_independent(PAW, 0b1111, larger)


def test_twin_sets_for_a_complete_bipartite_graph_with_unequal_sides():
    adj = complete_bipartite(2, 3)
    smaller, larger = twin_certificate(adj, full(adj), 0, 1, 2, 3)
    assert len(smaller) < len(larger)
    assert is_maximal_independent(adj, full(adj), smaller)
    assert is_maximal_independent(adj, full(adj), larger)


def test_degree_two_sets_work_inside_a_larger_graph():
    # a path 0-1-2-3 whose ends carry a triangle and two pendant vertices
    adj = graph(8, [(0, 1), (1, 2), (2, 3), (0, 4), (0, 5), (4, 5), (3, 6), (3, 7)])
    smaller, larger = degree_two_certificate(adj, full(adj), 4, 0, 1, 2, 3)
    assert len(smaller) < len(larger)
    assert is_maximal_independent(adj, full(adj), smaller)
    assert is_maximal_independent(adj, full(adj), larger)


def test_lemma_configurations_of_the_path_on_five_vertices():
    names = sorted(lemma.__name__ for lemma, _ in lemma_configurations(path(5), 0b11111))
    assert names == ["degree_two_certificate"] * 2 + ["pendant_certificate"] * 2


def test_lemmas_hold_wherever_they_apply_in_graphs_on_at_most_four_vertices():
    applied = 0
    for order in range(5):
        for adj in labelled_graphs(order):
            applied += len(check_lemmas(adj))
    assert applied > 0


def test_colouring_set_is_maximal_independent_for_all_small_graphs():
    for order in range(5):
        for adj in labelled_graphs(order):
            sets = maximal_independent_sets(adj, full(adj))
            for first in sets:
                for second in sets:
                    assert is_maximal_independent(adj, full(adj), colouring_set(adj, full(adj), first, second))


def test_colouring_sets_of_a_triangle_with_a_pendant_vertex_have_sizes_six_five_six():
    centre, pendant_and_corner = 0b0001, 0b1010
    pairs = [(centre, centre), (centre, pendant_and_corner), (pendant_and_corner, pendant_and_corner)]
    assert [len(colouring_set(PAW, 0b1111, first, second)) for first, second in pairs] == [6, 5, 6]


def test_square_is_well_covered_for_complete_graphs_only_among_small_connected_graphs():
    assert square_is_well_covered(complete(3))
    assert not square_is_well_covered(path(3))
    assert not square_is_well_covered(cycle(4))


def test_complete_product_is_well_covered_for_small_complete_graphs():
    assert complete_product_is_well_covered(2, 3)
    assert complete_product_is_well_covered(4, 4)


def test_component_orders_of_a_triangle_an_edge_and_a_point():
    adj = graph(6, [(0, 1), (1, 2), (0, 2), (3, 4)])
    assert sorted(component_orders(adj)) == [1, 2, 3]


def test_check_accepts_a_cluster_graph_on_six_vertices():
    assert check(graph(6, [(0, 1), (1, 2), (0, 2), (3, 4)])) == "cluster graph, square well-covered"


def test_from_graph6_reads_the_five_cycle_and_the_complete_graph():
    five_cycle = from_graph6("DUW")
    assert [bin(mask).count("1") for mask in five_cycle] == [2] * 5
    assert check(five_cycle) == "two adjacent vertices of degree two"
    assert from_graph6("C~") == complete(4)


def test_every_labelled_graph_on_at_most_four_vertices_passes():
    for order in range(5):
        for adj in labelled_graphs(order):
            check(adj)


def test_main_reports_no_failures_for_labelled_graphs(capsys):
    assert main(["--labelled", "3", "--lemmas"]) == 0
    assert "failures: 0" in capsys.readouterr().out
