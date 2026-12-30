from linkstar import Link, configure
from sixward import Ward


class CLink(Link, Ward):
    def build(self, l, h, d, r, cap):
        super().build(l, h, d, r, cap)
        # Independently valid bound for ancillary localizers, including the stress fixture.
        self.limit = (4, 1) if h <= 400 else (h, 100)
        return self


if __name__ == "__main__":
    import sys
    from starfind import log, solve, compress

    configure()
    for a in sys.argv[1:]:
        l, h, d, r, cap, cdep, wdep, level = map(int, a.split(","))
        obj = CLink().build(l, h, d, r, cap).supplement(cdep, 3).add(wdep, level)
        pr = obj.package()
        log(a, len(pr[1]), len(pr[2]), len(pr[3]), len(pr[4]))
        y, H, val = solve(*pr)
        lb, pack = compress(pr, y, H)
        open("wl" + a + ".xz", "wb").write(pack)
