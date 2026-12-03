import pytest

pytest.importorskip('scipy')

import ball_check  # noqa: E402


def test_ratios_of_the_ball_in_the_plane():
    assert abs(ball_check.ball_ratio('buckling', 2) - 1.796395) < 1e-6
    assert abs(ball_check.ball_ratio('plate', 2) - 4.331076) < 1e-6


def test_chain_holds_on_the_ball():
    for kind in ('buckling', 'plate'):
        for n in (2, 3, 6):
            c = ball_check.check(kind, n)
            assert c['ball'] <= c['quotient'] <= c['bound']
            assert c['eigenvalue_error'] < 1e-9 and c['equation_error'] < 1e-9


def test_main_reports_success(capsys):
    assert ball_check.main(['ball_check.py', '4']) == 0
    assert 'FAILED' not in capsys.readouterr().out
