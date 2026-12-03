from independent_check import main


def test_the_independent_check_agrees_with_the_table_of_the_readme(capsys):
    assert main() == 0
    assert 'All independent checks passed.' in capsys.readouterr().out
