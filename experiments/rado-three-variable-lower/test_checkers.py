import sys, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from verify_log import log_ok
from verify_padic import brute_ok, p_class_fn, padic_ok


class CheckerTests(unittest.TestCase):
    def test_padic_check_accepts_the_last_base_five_digit_for_2x_plus_7y_equals_z(self):
        self.assertEqual(padic_ok((2, 7, 1), 5, 1, 1, [0, 1, 2, 3]), (True, None))

    def test_padic_check_rejects_a_colouring_with_a_monochromatic_solution(self):
        ok, witness = padic_ok((2, 7, 1), 5, 1, 1, [0, 0, 0, 0])
        self.assertFalse(ok)
        self.assertFalse(brute_ok((2, 7, 1), p_class_fn(5, 1, 1), [0, 0, 0, 0], 50)[0])

    def test_padic_check_refuses_a_malformed_class_system(self):
        for p, m, k, col in ((5, 0, 1, []), (5, 1, 0, [0]), (4, 1, 1, [0, 1]), (5, 1, 1, [0, 1, 2]), (5, 1, 1, [0, 1, 2, 4])):
            with self.assertRaises(ValueError):
                padic_ok((1, 1, 2), p, m, k, col)

    def test_log_check_accepts_base_41_over_20_with_four_cells_for_x_plus_8y_equals_3z(self):
        self.assertEqual(log_ok((1, 8, 3), 41, 20, 1, 4, [0, 1, 2, 3]), (True, None))

    def test_log_check_rejects_one_colour(self):
        self.assertFalse(log_ok((1, 8, 3), 41, 20, 1, 4, [0, 0, 0, 0])[0])

    def test_log_check_refuses_a_malformed_class_system(self):
        for num, den, q, M, col in ((41, 20, 1, 0, []), (20, 20, 1, 4, [0, 1, 2, 3]), (41, 20, 1, 4, [0, 1, 2])):
            with self.assertRaises(ValueError):
                log_ok((1, 8, 3), num, den, q, M, col)


if __name__ == "__main__":
    unittest.main()
