"""Require each of the 135 released numerical labels to equal its certified label."""
import csv
import sys
from fractions import Fraction
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from lab import experiment

def key(values):
    return tuple(Fraction(str(value)) for value in values)

expected = {key((c['gamma'],c['omega'],c['width'],o['kick'])):o['regime']
            for c in experiment() for o in c['orbits']}
with Path(sys.argv[1]).open() as source:
    rows = list(csv.DictReader(source))
actual = {key([r[k] for k in ('gamma','omega','width','kick')]):r['regime'] for r in rows}
if len(rows) != 135 or actual != expected:
    raise SystemExit('The exported Lean labels and the replay grid differ.')
print('All 135 numerical classifications match their kernel-certified branches.')
