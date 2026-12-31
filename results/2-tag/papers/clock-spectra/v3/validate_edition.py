"""Check the full edition, the embedded proof files and the printed guide.

Requires Poppler. Use --rebuild to check byte-for-byte reproduction with
the same TeX, Pandoc and font versions. No file in the edition is replaced.
"""
import argparse
from datetime import date, datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from package import ROOT, SOURCES
from typeset_appendices import chapters

INFO = json.loads((ROOT / 'edition.json').read_text(encoding='utf-8'))
ARTICLE = INFO['manuscript']
APPENDIX, = INFO['supplements']
ATTACHMENT = INFO['proof_attachment']
DAY = date.fromisoformat(INFO['date'])
EPOCH = str(int(datetime(DAY.year, DAY.month, DAY.day, tzinfo=timezone.utc).timestamp()))
ENV = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, TZ='UTC', LC_ALL='C', PYTHONDONTWRITEBYTECODE='1')


def run(*args, cwd=ROOT, stdin=None):
    p = subprocess.run(args, cwd=cwd, env=ENV, input=stdin, encoding='utf-8',
                       errors='replace', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise SystemExit(p.stdout[-2000:])
    return p.stdout


def pdf(item):
    filename = item['pdf']
    metadata = run('pdfinfo', filename)
    assert int(re.search(r'(?m)^Pages:\s+(\d+)', metadata)[1]) == item['pages']
    assert INFO['authors'][0]['name'] in metadata
    source = (ROOT / item['tex']).read_text(encoding='utf-8')
    assert r'\usepackage[T1]{fontenc}' in source and r'\usepackage{lmodern}' in source
    pages = run('pdftotext', '-layout', filename, '-').split('\f')
    assert len(pages) == item['pages'] + 1 and not pages.pop().strip()
    assert DAY.strftime('%d %B %Y').upper() in pages[0]
    # Appendix E uses the wildcard pattern ??0? in its orbit certificates.
    assert all(p.strip() and '??' not in p.replace('??0?', '') for p in pages)
    print(filename, len(pages), 'pages')
    return pages


def check_print():
    article = pdf(ARTICLE)
    assert ATTACHMENT['sha256'] in ''.join(article)
    contents = pdf(APPENDIX)[0]
    targets = run('pdfinfo', '-dests', APPENDIX['pdf'])
    positions = re.findall(r'(?m)^\s*(\d+)\s+\[.*?\]\s+"note(\w+)"$', targets)
    assert len(positions) == len(chapters) == 20
    for (page, label), (tag, stem, _) in zip(positions, chapters):
        assert label == tag and stem + '.md' in SOURCES
        row = rf'(?m)^{tag}\s+.*?\s+{stem}\.md\s+{page}\s*$'
        assert re.search(row, contents), (tag, stem, page)
    print('All 20 printed note references match the named PDF destinations')


def attachment(tmp):
    name = ATTACHMENT['filename']
    listed = run('pdfdetach', '-list', ARTICLE['pdf'])
    assert re.findall(r'(?m)^\d+: (.*)$', listed) == [name]
    run('pdfdetach', '-save', '1', '-o', str(tmp / name), ARTICLE['pdf'])
    data = (tmp / name).read_bytes()
    assert data == (ROOT / name).read_bytes()
    digest = sha256(data).hexdigest()
    assert digest == ATTACHMENT['sha256'] and digest in (ROOT / 'proof-id.tex').read_text()
    assert len(set(SOURCES)) == len(SOURCES)
    with ZipFile(tmp / name) as z:
        assert z.namelist() == SOURCES and z.testzip() is None
        for f in SOURCES:
            assert Path(f).name == f and '\\' not in f
            assert z.read(f) == (ROOT / f).read_bytes().replace(b'\r\n', b'\n'), f
    print(len(SOURCES), 'proof files match the article attachment and edition digest', digest)


def guide():
    for path in ROOT.glob('*.md'):
        for link in re.findall(r'\]\(([^) ]*)\)', path.read_text(encoding='utf-8')):
            if ':' not in link:
                assert (ROOT / link.split('#')[0]).exists(), (path.name, link)
    readme = (ROOT / 'README.md').read_text(encoding='utf-8')
    examples = re.findall(r'```python\n(.*?)\n```', readme, re.S)
    assert len(examples) == 5
    for example in examples:
        run(sys.executable, '-B', '-', stdin=example)
    print('Local Markdown paths and', len(examples), 'Python examples passed')


def rebuild(tmp):
    for filename in [*SOURCES, ARTICLE['tex']]:
        shutil.copyfile(ROOT / filename, tmp / filename)
    run(sys.executable, '-B', ATTACHMENT['builder'], cwd=tmp)
    for _ in range(2):
        run('pdflatex', '-no-shell-escape', '-interaction=nonstopmode', '-halt-on-error',
            '-jobname=' + Path(ARTICLE['pdf']).stem, ARTICLE['tex'], cwd=tmp)
    run(sys.executable, '-B', APPENDIX['builder'], '.', str(tmp))
    for item in (ARTICLE, APPENDIX):
        log = (tmp / Path(item['pdf']).with_suffix('.log')).read_text(errors='replace')
        assert not re.search(r'Overfull|Missing character|undefined|multiply defined|LaTeX Warning', log)
    for f in (ATTACHMENT['filename'], 'proof-id.tex', ARTICLE['pdf'], APPENDIX['tex'], APPENDIX['pdf']):
        assert (tmp / f).read_bytes() == (ROOT / f).read_bytes(), 'Rebuilt file differs from ' + f
    print('The proof archive, generated TeX and both PDFs rebuild byte for byte')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild', action='store_true', help='compare a fresh build')
    options = parser.parse_args()
    if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
        parser.error('use Python with assertions enabled and unset PYTHONOPTIMIZE')
    check_print()
    guide()
    with TemporaryDirectory() as staging:
        temp = Path(staging)
        attachment(temp)
        if options.rebuild:
            rebuild(temp)
