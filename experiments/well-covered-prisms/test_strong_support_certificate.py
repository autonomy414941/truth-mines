import io
import itertools

import pytest

import enumerate_well_covered_prisms
import independent_check
import strong_support_certificate
from enumerate_well_covered_prisms import (
    decode_graph6,
    has_four_cycle,
    is_well_covered,
    isolatable_vertices,
    maximal_independent_sets,
    prism,
)
from strong_support_certificate import (
    certificate,
    check_certificate,
    far_parts,
    has_triangle,
    isolating_sets,
    local_certificates,
    open_neighbourhood,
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


def labelled_triangle_free_graphs(order):
    pairs = list(itertools.combinations(range(order), 2))
    for mask in range(1 << len(pairs)):
        adj = graph(order, [pair for i, pair in enumerate(pairs) if mask >> i & 1])
        if not has_triangle(adj, order):
            yield adj


# One graph and vertex for each step of the proof, as graph6 strings.
STEP_EXAMPLES = [
    ('vertical', 'DFw', 0),
    ('twins', 'GCR`v?', 2),
    ('shared', 'H?ABCt{', 3),
    ('star', 'G?`cjo', 3),
    ('path', 'FCR`o', 2),
]


@pytest.mark.parametrize('step, graph6, x', STEP_EXAMPLES)
def test_certificate_comes_from_the_expected_step_and_is_valid(step, graph6, x):
    n, adj = decode_graph6(graph6)
    found, layer1, layer2, support, leaf_a, leaf_b = certificate(adj, n, x)
    assert found == step
    assert check_certificate(adj, n, layer1, layer2, support, leaf_a, leaf_b)


@pytest.mark.parametrize('step, graph6, x', STEP_EXAMPLES)
def test_certified_graph_has_a_prism_that_is_not_well_covered(step, graph6, x):
    n, adj = decode_graph6(graph6)
    assert x in isolatable_vertices(adj, n)
    assert not is_well_covered(prism(adj, n), 2 * n)


def test_decode_graph6_reads_the_five_cycle():
    n, adj = decode_graph6('DUW')
    assert n == 5
    assert sorted(a.bit_count() for a in adj) == [2] * 5
    assert not has_triangle(adj, n)
    assert not has_four_cycle(adj, n)


def test_prism_joins_the_two_copies_of_every_vertex():
    adj = path(3)
    padj = prism(adj, 3)
    assert padj[0] == 1 << 1 | 1 << 3
    assert padj[4] == 1 << 3 | 1 << 5 | 1 << 1


def test_end_of_a_path_is_isolated_by_the_other_end():
    adj = path(3)
    assert isolating_sets(adj, 3, 0) == [1 << 2]
    assert isolating_sets(adj, 3, 1) == []
    assert isolatable_vertices(adj, 3) == [0, 2]


def test_isolated_vertex_is_isolatable():
    adj = graph(3, [(0, 1)])
    assert isolatable_vertices(adj, 3) == [2]


def test_five_cycle_has_no_isolatable_vertex_and_a_well_covered_prism():
    adj = cycle(5)
    assert isolatable_vertices(adj, 5) == []
    assert is_well_covered(prism(adj, 5), 10)


def test_seven_cycle_has_isolatable_vertices_and_a_prism_that_is_not_well_covered():
    adj = cycle(7)
    assert isolatable_vertices(adj, 7) == list(range(7))
    assert not is_well_covered(prism(adj, 7), 14)


def test_maximal_independent_sets_of_a_four_cycle_are_the_two_diagonals():
    adj = cycle(4)
    assert sorted(maximal_independent_sets(adj, 0b1111)) == [0b0101, 0b1010]


def test_far_parts_are_far_from_the_neighbours_and_maximal_under_inclusion():
    n, adj = decode_graph6('H?ABCt{')
    for x in isolatable_vertices(adj, n):
        second = open_neighbourhood(adj, adj[x])
        every = {J & ~second for J in isolating_sets(adj, n, x)}
        parts = far_parts(adj, n, x)
        assert parts
        for q in parts:
            assert q in every
            assert not q & second
            assert not any(q != other and q & ~other == 0 for other in every)


def test_check_certificate_accepts_the_vertical_certificate_of_a_path():
    adj = path(3)
    step, layer1, layer2, support, leaf_a, leaf_b = certificate(adj, 3, 0)
    assert (step, support) == ('vertical', (0, 1))
    assert {leaf_a, leaf_b} == {(0, 2), (1, 1)}
    assert check_certificate(adj, 3, layer1, layer2, support, leaf_a, leaf_b)


def test_check_certificate_rejects_a_leaf_with_a_second_neighbour():
    adj = path(3)
    assert not check_certificate(adj, 3, 0, 0, (0, 1), (0, 2), (1, 1))


def test_check_certificate_rejects_a_set_that_is_not_independent():
    adj = path(3)
    assert not check_certificate(adj, 3, 0b011, 0, (2, 2), (2, 1), (1, 2))
    assert not check_certificate(adj, 3, 0b100, 0b100, (0, 1), (0, 2), (1, 1))


def test_check_certificate_rejects_a_removed_support():
    adj = path(3)
    assert not check_certificate(adj, 3, 0b001, 0b100, (0, 1), (0, 2), (1, 1))


def test_local_certificates_are_valid_on_the_example_graphs():
    for _, graph6, _ in STEP_EXAMPLES:
        n, adj = decode_graph6(graph6)
        for x in isolatable_vertices(adj, n):
            if not adj[x]:
                continue
            found = list(local_certificates(adj, n, x))
            for _, layer1, layer2, support, leaf_a, leaf_b in found:
                assert check_certificate(adj, n, layer1, layer2, support, leaf_a, leaf_b)


@pytest.mark.parametrize('order', [1, 2, 3, 4, 5])
def test_prism_is_well_covered_exactly_when_isolatable_vertices_are_isolated(order):
    for adj in labelled_triangle_free_graphs(order):
        isolatable = isolatable_vertices(adj, order)
        expected = all(adj[x] == 0 for x in isolatable)
        assert is_well_covered(prism(adj, order), 2 * order) == expected


@pytest.mark.parametrize('order', [3, 4, 5, 6])
def test_every_isolatable_vertex_with_a_neighbour_gets_a_valid_certificate(order):
    for adj in labelled_triangle_free_graphs(order):
        for x in range(order):
            if not adj[x] or not isolating_sets(adj, order, x):
                continue
            for far in far_parts(adj, order, x):
                _, layer1, layer2, support, leaf_a, leaf_b = certificate(adj, order, x, far)
                assert check_certificate(adj, order, layer1, layer2, support, leaf_a, leaf_b)


def test_certificate_program_reports_the_steps(monkeypatch, capsys):
    monkeypatch.setattr('sys.stdin', io.StringIO('FCR`o\nDUW\n'))
    assert strong_support_certificate.main() == 0
    last = capsys.readouterr().out.strip().splitlines()[-1]
    assert last == 'graphs=2 pairs=5 choices=5 local=4 failed=0 path=1 vertical=4'


def test_certificate_program_stops_at_a_graph_with_a_triangle(monkeypatch):
    monkeypatch.setattr('sys.stdin', io.StringIO('Bw\n'))
    with pytest.raises(SystemExit):
        strong_support_certificate.main()


def test_enumeration_lists_the_five_cycle_and_skips_a_graph_with_an_isolatable_vertex(monkeypatch, capsys):
    monkeypatch.setattr('sys.stdin', io.StringIO('DUW\nFCR`o\n'))
    enumerate_well_covered_prisms.main()
    lines = capsys.readouterr().out.strip().splitlines()
    assert lines[0] == 'DUW n=5 m=5 base_well_covered=True four_cycle=False isolatable=[]'
    assert lines[-1] == ('summary: graphs=2 well_covered_prisms=1 with_isolatable_vertex=0 '
                         'base_not_well_covered=0')


def test_independent_check_agrees_with_the_certificate_program(monkeypatch, capsys):
    monkeypatch.setattr('sys.stdin', io.TextIOWrapper(io.BytesIO(b'FCR`o\nDUW\n')))
    assert independent_check.main() == 0
    last = capsys.readouterr().out.strip().splitlines()[-1]
    assert last == ('graphs=2 well_covered_prisms=1 graph_x_pairs=5 graph_x_Q_choices=5 '
                    'certificates_c=4 endings_d[L2=4 L3=0 L4=0 L8=0 L11=1] failures=0')


def test_independent_check_fails_on_a_graph_with_a_triangle(monkeypatch, capsys):
    monkeypatch.setattr('sys.stdin', io.TextIOWrapper(io.BytesIO(b'Bw\n')))
    assert independent_check.main() == 1
    assert 'failures=1' in capsys.readouterr().out
