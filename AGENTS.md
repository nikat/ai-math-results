# Instructions for AI math results

## Language

**English only.** Use English for all repository content and Git history. This includes filenames, manuscripts, documentation, code comments, command output, commit messages, branch names, pull requests, tags and release notes. Keep a single English README at each level. Do not create translations, language switches or localized copies. A conversation in another language does not change this rule.

## Publication structure

- Use `results/<topic>/papers/<paper>/vN/`. Keep a stable directory for each paper and start local numbering at `v1`. Record the archive identifiers separately.
- Store the TeX, PDF, supplements and publication metadata together. Preserve released manuscripts and add a new directory for each subsequent edition.
- Keep the Lean project, its pinned toolchain and reusable code in the topic directory. Cite the exact proof commit for each edition. Include the examples required to reproduce the paper.
- Accept only approved publication files. Keep private work, internal URLs and unrelated research history out of this repository.

## Review

Check the paper, proof references and relative links in both directions. Run the relevant commands in [VERIFICATION.md](VERIFICATION.md). Verify the main declarations and their axiom dependencies. Distinguish formal theorems from finite checks, external results and open questions.

For a new release, use one pull request with a self-contained proof commit followed by the manuscript and index updates. Preserve the cited proof commit with a merge commit. A published manuscript that already cites a stable source revision retains that citation.

## Continuous verification

The [Verify workflow](.github/workflows/verify.yml) runs on every pull request and on `main`. It builds each topic from scratch, fails on `sorry` or any axiom beyond `propext`, `Classical.choice` and `Quot.sound`, requires a report for every `#print axioms` command in the sources, runs `make check` and `make replay`, and confirms that each manuscript changed by the pull request cites a proof commit from the branch whose Lean code has not changed since. Add a `#print axioms` command for the main theorem of each paper. Extend the root Makefile when a topic is added.

## Archiving

Zenodo archives each GitHub release and assigns a DOI using [.zenodo.json](.zenodo.json). Publish a release only from the proof tag of an approved edition.
