import copy
import gzip
import json
import os
import subprocess
import sys
from fractions import Fraction as Fr

import pytest

import verify_bounds
from exact_check import Rejected
from ratio_system import Model

HERE = os.path.dirname(os.path.abspath(__file__))
SHIPPED = os.path.join(HERE, 'certificates.json.gz')


@pytest.fixture(scope='module')
def data():
    return verify_bounds.load(SHIPPED)


@pytest.fixture(scope='module')
def plate_models():
    return {False: Model('plate', Fr(100), 1), True: Model('plate', Fr(100), 2)}


def run(path):
    return subprocess.run([sys.executable, '-O', os.path.join(HERE, 'verify_bounds.py'), path],
                          capture_output=True, text=True, cwd=HERE)


def test_accepts_the_shipped_file_and_prints_both_bounds():
    out = run(SHIPPED)
    assert out.returncode == 0
    assert 'buckling: lambda_2/lambda_1 <= 991/500' in out.stdout
    assert 'plate: lambda_2/lambda_1 <= 2501/500' in out.stdout


def test_accepts_the_same_content_as_plain_json(tmp_path, data):
    path = tmp_path / 'certificates.json'
    path.write_text(json.dumps(data))
    assert run(str(path)).returncode == 0


def test_rejects_a_file_with_a_gap_between_cells(tmp_path, data):
    damaged = copy.deepcopy(data)
    cells = damaged['plate']['cells']
    del cells[len(cells) // 2]
    path = tmp_path / 'gap.json.gz'
    with gzip.open(path, 'wt') as f:
        json.dump(damaged, f)
    out = run(str(path))
    assert out.returncode != 0 and 'REJECTED' in out.stderr and 'gap' in out.stderr


def test_bound_rejects_cells_without_an_upper_end_cell(data):
    damaged = {'lam1': data['plate']['lam1'], 't': data['plate']['t'],
               'cells': [c for c in data['plate']['cells'] if c['hi'] is not None][:2]}
    with pytest.raises(Rejected, match='upper end'):
        verify_bounds.bound('plate', damaged)


def test_check_cell_returns_the_ends_of_a_valid_cell(data, plate_models):
    cell = data['plate']['cells'][3]
    t = verify_bounds.rational(data['plate']['t'])
    assert verify_bounds.check_cell(plate_models, t, cell) == (Fr(cell['lo']), Fr(cell['hi']))


def test_check_cell_rejects_a_changed_matrix_entry(data, plate_models):
    cell = copy.deepcopy(data['plate']['cells'][3])
    cell['Z'][0][5][2] = str(Fr(cell['Z'][0][5][2]) + Fr(1, 10 ** 9))
    with pytest.raises(Rejected, match='depends on the moments'):
        verify_bounds.check_cell(plate_models, verify_bounds.rational(data['plate']['t']), cell)


def test_check_cell_rejects_a_larger_bound_than_the_certificate_was_made_for(data, plate_models):
    cell = data['plate']['cells'][3]
    with pytest.raises(Rejected):
        verify_bounds.check_cell(plate_models, Fr(4), cell)


def test_check_cell_rejects_a_negative_inequality_multiplier(data, plate_models):
    cell = copy.deepcopy(data['plate']['cells'][3])
    cell['nu']['lower'] = '-1'
    with pytest.raises(Rejected, match='negative multiplier'):
        verify_bounds.check_cell(plate_models, verify_bounds.rational(data['plate']['t']), cell)


def test_check_cell_rejects_a_multiplier_that_is_not_positive_definite(data, plate_models):
    cell = copy.deepcopy(data['plate']['cells'][0])
    cell['Z'][1] = [['-1'], ['0', '1']]
    with pytest.raises(Rejected, match='positive definite'):
        verify_bounds.check_cell(plate_models, verify_bounds.rational(data['plate']['t']), cell)


def test_check_cell_rejects_a_wider_cell_than_the_certificate_was_made_for(data, plate_models):
    cell = copy.deepcopy(data['plate']['cells'][3])
    cell['hi'] = str(Fr(cell['hi']) + Fr(1, 100))
    with pytest.raises(Rejected):
        verify_bounds.check_cell(plate_models, verify_bounds.rational(data['plate']['t']), cell)


def test_rational_reads_fraction_strings_and_rejects_json_numbers():
    assert verify_bounds.rational('-3/4') == Fr(-3, 4)
    for bad in (0.5, 1, '0.5', '1e3', '1/0', ' 1', '1/2\n'):
        with pytest.raises(Rejected):
            verify_bounds.rational(bad)


def test_bound_rejects_t_not_above_one(data):
    damaged = dict(data['plate'], t='1')
    with pytest.raises(Rejected, match='exceed 1'):
        verify_bounds.bound('plate', damaged)


def test_load_rejects_a_json_number_and_a_repeated_key(tmp_path):
    for name, text in (('number.json', '{"buckling": {"lam1": 15.0}}'), ('integer.json', '{"t": 2}'),
                       ('repeated.json', '{"t": "2", "t": "3"}')):
        path = tmp_path / name
        path.write_text(text)
        with pytest.raises(Rejected):
            verify_bounds.load(str(path))


def test_check_cell_rejects_a_missing_and_an_unknown_key(data, plate_models):
    t = verify_bounds.rational(data['plate']['t'])
    missing = {k: v for k, v in data['plate']['cells'][0].items() if k != 'lo'}
    unknown = dict(data['plate']['cells'][3], note='x')
    for cell in (missing, unknown):
        with pytest.raises(Rejected, match='keys'):
            verify_bounds.check_cell(plate_models, t, cell)


def test_the_independent_verifier_accepts_the_shipped_file():
    out = subprocess.run([sys.executable, '-O', os.path.join(HERE, 'independent_verify.py'), SHIPPED],
                         capture_output=True, text=True, cwd=HERE)
    assert out.returncode == 0
    assert '991/500' in out.stdout and '2501/500' in out.stdout


def test_require_cover_accepts_cells_that_touch_overlap_or_share_a_lower_end():
    verify_bounds.require_cover([(None, Fr(0)), (Fr(0), Fr(1)), (Fr(1), None)])
    verify_bounds.require_cover([(Fr(1, 2), None), (Fr(0), Fr(1)), (None, Fr(1, 3)), (None, Fr(-5))])
    verify_bounds.require_cover([(None, Fr(0)), (Fr(0), Fr(1, 2)), (Fr(0), Fr(2)), (Fr(0), Fr(1)), (Fr(2), None)])


def test_require_cover_rejects_a_gap_and_a_missing_end_cell():
    with pytest.raises(Rejected, match='gap'):
        verify_bounds.require_cover([(None, Fr(0)), (Fr(1, 10), Fr(1)), (Fr(1), None)])
    with pytest.raises(Rejected, match='gap'):
        verify_bounds.require_cover([(None, Fr(0)), (Fr(0), Fr(1, 2)), (Fr(0), Fr(1)), (Fr(3, 2), None)])
    with pytest.raises(Rejected, match='lower end'):
        verify_bounds.require_cover([(Fr(0), Fr(1)), (Fr(1), None)])
    with pytest.raises(Rejected, match='upper end'):
        verify_bounds.require_cover([(None, Fr(0)), (Fr(0), Fr(1))])
