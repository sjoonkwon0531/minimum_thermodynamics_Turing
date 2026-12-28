"""Return the source of one recorded cell from the scripts in this folder (blocks that start with '# %% [n]')."""
import glob, os, re
def cell(n):
    for f in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), '*.py'))):
        parts = re.split(r'(?m)^# %% \[(\d+)\].*\n', open(f).read())
        for k, src in zip(parts[1::2], parts[2::2]):
            if int(k) == n: return src
    raise KeyError(n)
