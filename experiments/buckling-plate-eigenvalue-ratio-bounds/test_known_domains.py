import os
from fractions import Fraction as Fr

import pytest

pytest.importorskip('scipy')

import known_domains
from verify_bounds import load

DATA = load(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'certificates.json.gz'))


@pytest.mark.parametrize('kind, ratio', [('buckling', 1.796), ('plate', 4.3311)])
def test_the_disk_satisfies_the_system_at_its_ratio_and_fails_it_at_the_certified_bound(kind, ratio):
    r = known_domains.report(kind, Fr(DATA[kind]['t']))
    assert abs(r['ratio'] - ratio) < 1e-3
    assert r['equalities off centre'] < 1e-9 and r['equalities centred'] < 1e-9
    assert r['gram min eigenvalue'] > -1e-9
    assert r['ritz min eigenvalue at the ratio'] > -1e-9
    assert r['ritz min eigenvalue at the bound'] < 0
