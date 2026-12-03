"""verify.py accepts the 2 x 4 x 4 certificate and rejects tampered copies of it."""

import io
import lzma
import os
import tempfile
import unittest
from contextlib import redirect_stdout

import verify

HERE = os.path.dirname(os.path.abspath(__file__))
CERTIFICATE = os.path.join(HERE, "data", "certificate-2-4-4.txt.xz")


def run(path: str) -> str:
    out = io.StringIO()
    old = os.sys.argv
    os.sys.argv = ["verify.py", path]
    try:
        with redirect_stdout(out):
            verify.main()
    finally:
        os.sys.argv = old
    return out.getvalue()


class TamperedCertificate:
    def __init__(self, edit):
        with lzma.open(CERTIFICATE, "rt") as handle:
            self.lines = handle.read().splitlines()
        edit(self.lines)

    def __enter__(self) -> str:
        handle, self.path = tempfile.mkstemp(suffix=".txt.xz")
        os.close(handle)
        with lzma.open(self.path, "wt") as out:
            out.write("\n".join(self.lines) + "\n")
        return self.path

    def __exit__(self, *exc) -> None:
        os.remove(self.path)


def scale_lambda(lines, factor_num, factor_den):
    head = lines[0].split()
    num, den = (int(a) for a in head[6].split("/"))
    head[6] = f"{num * factor_num}/{den * factor_den}"
    lines[0] = " ".join(head)


class VerifyTests(unittest.TestCase):
    def test_certifies_the_bound(self) -> None:
        self.assertIn("CERTIFIED: hard-core entropy constant kappa_4 <= 1.4249153697", run(CERTIFICATE))

    def test_rejects_a_smaller_lambda(self) -> None:
        with TamperedCertificate(lambda lines: scale_lambda(lines, 10 ** 6 - 1, 10 ** 6)) as path:
            with self.assertRaisesRegex(verify.CertificateError, r"lambda v\(s\)"):
                run(path)

    def test_rejects_a_lowered_value(self) -> None:
        def lower(lines):
            sigma1, sigma2, value = lines[1].split()
            lines[1] = f"{sigma1} {sigma2} {int(value) * 99 // 100}"
        with TamperedCertificate(lower) as path:
            with self.assertRaisesRegex(verify.CertificateError, r"lambda v\(s\)"):
                run(path)

    def test_rejects_a_missing_orbit(self) -> None:
        with TamperedCertificate(lambda lines: lines.pop()) as path:
            with self.assertRaisesRegex(verify.CertificateError, r"no stored value"):
                run(path)

    def test_rejects_a_repeated_orbit(self) -> None:
        with TamperedCertificate(lambda lines: lines.append(lines[-1])) as path:
            with self.assertRaisesRegex(verify.CertificateError, r"stored twice"):
                run(path)


if __name__ == "__main__":
    unittest.main()
