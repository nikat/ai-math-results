"""Run the finite proof calculations. Use --all for optional tests and censuses."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ENV = dict(os.environ, PYTHONHASHSEED='0', PYTHONDONTWRITEBYTECODE='1')


def run(*command):
    print('+', *command, flush=True)
    result = subprocess.run(command, cwd=ROOT, env=ENV, stdout=subprocess.PIPE,
                            text=True, encoding='utf-8')
    print(result.stdout, end='', flush=True)
    result.check_returncode()
    return result.stdout


def py(name, *args):
    return run(sys.executable, '-B', name, *args)


def compare(actual, filename):
    if actual != (ROOT / filename).read_text(encoding='utf-8'):
        raise SystemExit(f'Output differs from {filename}')
    print('Matched', filename, flush=True)


def proof():
    print('Finite calculations used in the proofs')
    py('check_growth.py')
    py('check_subcritical.py')
    compare(py('check_eraser.py') + py('check_length18.py'), 'eraser_checks.txt')
    compare(py('survey_eraser.py'), 'resolved.txt')
    py('check_counts.py')
    irreducible = 'irr_classify.py\n' + py('irr_classify.py')
    saved = (ROOT / 'verified.txt').read_text(encoding='utf-8')
    if not saved.split('irr_lift_check.py\n')[0].endswith(irreducible):
        raise SystemExit('Irreducible checks differ from verified.txt')
    print('Finite proof calculations passed')
    return irreducible


def extra(irreducible):
    print('Optional comparisons, examples and censuses')
    with tempfile.TemporaryDirectory() as d:
        exe = str(Path(d).resolve() / 'trace_odd')
        run(*shlex.split(os.environ.get('CXX', 'c++')), '-std=c++17', '-O3',
            'trace_odd.cpp', '-o', exe)
        compare(run(exe), 'trproof.txt')
    first = ''.join(f + '\n' + py(f) for f in ('check_periodic.py', 'ps_verify.py'))
    old_lift = 'irr_lift_check.py\n' + py('irr_lift_check.py')
    compare(first + irreducible + old_lift, 'verified.txt')
    py('check_inverse.py', 'formal')
    py('check_inverse.py', 'regression')
    py('verify_spectra.py')
    py('check_trace.py')
    py('check_primitive.py')
    py('check_walks.py')
    py('check_periods.py')
    py('check_maximal.py')
    py('check_alternating.py')
    py('check_actions.py')
    py('check_masks.py')
    compare(py('check_complete.py'), 'short_check.txt')
    compare(py('check_four.py'), 'four_check.txt')
    py('audit.py')
    compare(py('survey.py'), 'survey.txt')
    compare(py('clock_decide.py', '--census', '3', '--renamings'), 'ps_census3.txt')
    compare(py('clock_decide.py', '--census', '4'), 'ps_census4.txt')
    for cap in ('4', '5', '6'):
        compare(py('ps_fastcensus.py', cap), f'ps_census{cap}.txt')
    print('Optional checks passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all', action='store_true', help='include optional checks')
    args = parser.parse_args()
    if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
        parser.error('use Python with assertions enabled and unset PYTHONOPTIMIZE')
    logs = proof()
    if args.all:
        extra(logs)
