"""Freeze the listed proof sources for embedding in the second edition PDF."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_STORED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent
SOURCES = """
ClockSpectra.md
Complete.md
Costs.md
Eraser.md
KModule.md
KSupport.md
Periodic.md
README.md
Recognition.md
Singleton.md
Split.md
TraceOdd.md
Triangular.md
audit.py
check_complete.py
check_eraser.py
check_four.py
check_inverse.py
check_length18.py
check_masks.py
check_periodic.py
check_subcritical.py
clock_decide.py
eraser.py
eraser_checks.txt
four_check.txt
irr_classify.py
irr_lift_check.py
irr_proof.md
literature.md
package.py
periodic.py
periodic_fast.py
ps_census3.txt
ps_census4.txt
ps_census5.txt
ps_census6.txt
ps_double.md
ps_equal.md
ps_fastcensus.py
ps_pair.py
ps_verify.py
recognizer.py
reproduce.py
resolved.txt
sandwich.py
short_check.txt
singleton_source.py
sink_closed.md
sink_closed.py
sink_four.md
sink_four.py
sink_inverse.md
sink_odd.md
sink_radix.md
survey.py
survey.txt
survey_eraser.py
trace_odd.cpp
trproof.txt
verified.txt
verify_spectra.py
""".split()


def build():
    archive = ROOT / 'ClockSpectra-Proofs.zip'
    with ZipFile(archive, 'w') as z:
        for name in SOURCES:
            entry = ZipInfo(name, (2026, 12, 29, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            entry.compress_type = ZIP_STORED
            data = (ROOT / name).read_bytes().replace(b'\r\n', b'\n')
            z.writestr(entry, data)
    digest = sha256(archive.read_bytes()).hexdigest()
    (ROOT / 'proof-id.tex').write_bytes(('\\def\\ProofDigest{' + digest + '}\n').encode())
    print(archive.name, digest)


if __name__ == '__main__':
    build()
