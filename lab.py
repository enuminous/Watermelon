"""Replay the Watermelon lab with Python 3.9+ and the standard library."""
import argparse
import csv
import io
import itertools
import json
import math
import re
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent
RADIUS = 12.0
FLOOR = 3.0
DRIVES = (3.0, 3.07, 3.08, 3.081, 5.0)
GRID = tuple(itertools.product((.04, .08, .12), (.16, .20, .24), (.5, 1., 2.)))
DATA = re.compile(r'(<script type="application/json" id="dataset">).*?(</script>)', re.S)


@dataclass(frozen=True)
class Oscillator:
    gamma: float = .08
    omega: float = .2
    width: float = 1.

    def __post_init__(self):
        if not (0 < self.gamma < 2*self.omega and 0 < self.width < RADIUS):
            raise ValueError("Select an underdamped oscillator with an interior shelf.")

    @property
    def a(self):
        return RADIUS - self.width

    @property
    def beta(self):
        return math.sqrt(self.omega**2 - (self.gamma/2)**2)

    def inner(self, kick):
        """Harmonic fixed point before the trajectory enters the shelf."""
        period = math.pi / self.beta
        energy = kick / -math.expm1(-self.gamma * period)
        peak_time = math.atan2(self.beta, self.gamma/2) / self.beta
        speed = math.sqrt(2*energy)
        return energy, period, speed * self.unit_launch(peak_time)

    def unit_launch(self, t):
        return math.exp(-self.gamma*t/2) * math.sin(self.beta*t) / self.beta

    def shell_arc(self, entry):
        """Evaluate a wall-return trajectory using its outward shelf-entry speed."""
        drag = self.gamma * self.width
        inward = entry - 2*drag
        if inward < 0:
            raise ValueError("The orbit cannot return across the shelf.")
        half = self.gamma/2
        out_time = math.atan2(self.beta*self.a, entry+half*self.a) / self.beta
        in_time = math.atan2(self.beta*self.a, inward-half*self.a) / self.beta
        launch = self.a / self.unit_launch(out_time)
        returning = math.exp(-half*in_time) * math.hypot(self.a*self.beta, half*self.a-inward)
        energy = launch**2/2
        loss = energy - returning**2/2
        return loss, energy, out_time, in_time

    def thresholds(self):
        _, _, unit_peak = self.inner(1)
        graze = (self.a / unit_peak)**2
        limiting_speed = 2*self.gamma*self.width
        critical, *_ = self.shell_arc(limiting_speed)
        return graze, critical

    def orbit(self, kick):
        graze, critical = self.thresholds()
        if kick <= graze:
            energy, period, peak = self.inner(kick)
            position = lambda t: math.sqrt(2*energy) * self.unit_launch(t)
            regime = 'interior' if kick < graze else 'inner grazing limit'
        elif kick <= critical:
            return dict(regime='no regular periodic orbit', period=None, peak=None, trace=[])
        else:
            lower = 2*self.gamma*self.width
            upper = lower+1
            while self.shell_arc(upper)[0] < kick:
                upper *= 2
            for _ in range(62):
                mid = (lower+upper)/2
                if self.shell_arc(mid)[0] < kick:
                    lower = mid
                else:
                    upper = mid
            entry = upper
            drag = self.gamma*self.width
            inward = entry - 2*drag
            _, energy, t1, t4 = self.shell_arc(entry)
            t2 = -math.log1p(-drag/entry) / self.gamma
            t3 = math.log1p(drag/inward) / self.gamma
            period = t1+t2+t3+t4
            peak = RADIUS
            regime = 'shell return'

            def position(t):
                if t <= t1:
                    return math.sqrt(2*energy)*self.unit_launch(t)
                t -= t1
                if t <= t2:
                    return self.a - entry*math.expm1(-self.gamma*t)/self.gamma
                t -= t2
                if t <= t3:
                    return RADIUS + (entry-drag)*math.expm1(-self.gamma*t)/self.gamma
                t -= t3
                c = math.cos(self.beta*t)*math.exp(-self.gamma*t/2)
                return self.a*c + (self.gamma*self.a/2-inward)*self.unit_launch(t)

        # Include the exact peak/reflection so the displayed wall contact is visible.
        peak_time = (t1+t2) if regime == 'shell return' else math.atan2(self.beta, self.gamma/2)/self.beta
        phases = sorted(set([i/80 for i in range(81)] + [peak_time/period]))
        trace = [[round(phase, 7), round(position(phase*period), 7)] for phase in phases]
        return dict(regime=regime, period=period, peak=peak, launch_energy=energy,
                    multiplier=math.exp(-self.gamma*period), trace=trace)


def experiment():
    cases = []
    for gamma, omega, width in GRID:
        model = Oscillator(gamma, omega, width)
        graze, critical = model.thresholds()
        cases.append(dict(gamma=gamma, omega=omega, width=width, graze=graze,
                          critical=critical, floor_above_threshold=FLOOR > critical,
                          orbits=[dict(kick=j, **model.orbit(j)) for j in DRIVES]))
    return cases


def compare_upstream(cases, path):
    raw = json.loads(path.read_text())
    rows = {(r['gamma'], r['omega'], r['band_width']): r for r in raw['grid']}
    if set(rows) != set(GRID):
        raise ValueError("The upstream grid differs.")
    for local in cases:
        row = rows[local['gamma'],local['omega'],local['width']]
        for local_key, ref_key in [('graze','J_graze'), ('critical','J_crit')]:
            if not math.isclose(local[local_key],row[ref_key],rel_tol=1e-12):
                raise ValueError(f"Threshold mismatch at {row[ref_key]}")
    print("All 54 thresholds agree with the supplied upstream replay (relative tolerance 1e-12).")


def quantize(x):
    if isinstance(x, float):
        return round(x, 10)
    if isinstance(x, list):
        return [quantize(v) for v in x]
    if isinstance(x, dict):
        return {k:quantize(v) for k,v in x.items()}
    return x


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate results and offline lab data')
    parser.add_argument('--compare', type=Path, help='check an upstream DRV reference results.json')
    args = parser.parse_args()
    cases = experiment()
    ref = next(c for c in cases if (c['gamma'],c['omega'],c['width']) == (.08,.20,1))
    floor, gap, rounded, above, five = ref['orbits']
    expected = [(ref['graze'],3.058843385063297),(ref['critical'],3.0808066846511166),
                (floor['peak'],10.893681957401318),(five['period'],9.638611257566753),
                (five['launch_energy'],7.268050808342798),(five['multiplier'],.4625091674996027)]
    if any(abs(actual-want)>1e-10 for actual,want in expected):
        raise ValueError("Reference regression failed.")
    if any(o['trace'] for o in (gap,rounded)) or above['regime'] != 'shell return':
        raise ValueError("Boundary classification failed.")
    if Oscillator().orbit(ref['critical'])['period'] is not None:
        raise ValueError("The limiting shell trajectory must have no finite period.")
    count = sum(c['floor_above_threshold'] for c in cases)
    if count != 13:
        raise ValueError(f"Floor reaches a repeating shell orbit in {count}/27 configurations.")
    if args.compare:
        compare_upstream(cases,args.compare)

    ref_summary = {k:v for k,v in ref.items() if k!='orbits'}
    ref_summary['orbits'] = [{k:v for k,v in o.items() if k!='trace'} for o in ref['orbits']]
    ref_summary['threshold_minus_floor'] = ref['critical'] - FLOOR
    ref_summary['floor_sufficient_cases'] = count
    ref_summary['grid_cases'] = len(cases)
    ref_summary['area_examples'] = [dict(planck_areas=a,entropy_over_kB=a/4,J_appendix=a/48)
                                    for a in (96,144,192)]
    rows = io.StringIO(newline='')
    keys = ('gamma','omega','width','graze','critical','floor_above_threshold')
    writer = csv.DictWriter(rows, keys, lineterminator='\n', extrasaction='ignore')
    writer.writeheader()
    writer.writerows(quantize(cases))
    page = ROOT/'index.html'
    current = page.read_text(encoding='utf-8')
    data = json.dumps(quantize(cases), separators=(',',':'), allow_nan=False)
    updated, n = DATA.subn(lambda m:m[1]+data+m[2],current)
    if n != 1:
        raise ValueError("Offline page must contain one dataset.")
    outputs = {ROOT/'results/reference.json':json.dumps(quantize(ref_summary),indent=2)+'\n',
               ROOT/'results/sensitivity.csv':rows.getvalue(), page:updated}
    for p, value in outputs.items():
        if args.write:
            p.parent.mkdir(exist_ok=True)
            p.write_text(value,encoding='utf-8')
        elif p.read_text(encoding='utf-8') != value:
            raise SystemExit(f"Mismatch in {p.name}; inspect or use --write.")
    print(f"Checked {len(cases)} parameter sets, {len(cases)*len(DRIVES)} drive cases. "
          f"Reference Jcrit={ref['critical']:.10f}; floor sufficient in {count}/{len(cases)}.")


if __name__ == '__main__':
    main()
