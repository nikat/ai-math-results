# Instructions for AI math results

## Language

**English only.** Use English for all repository content and Git history. This includes filenames, manuscripts, documentation, code comments, command output, commit messages, branch names, pull requests, tags and release notes. Keep a single English README at each level. Do not create translations, language switches or localized copies. A conversation in another language does not change this rule.

## Publication structure

- Use `results/<topic>/papers/<paper>/vN/`. Keep a stable directory for each paper and start local numbering at `v1`. Record the archive identifiers separately.
- Store the TeX, PDF, supplements and `edition.json` together. Preserve released manuscripts and add a new directory for each subsequent edition.
- Keep the Lean project, its pinned toolchain and reusable code in the topic directory. Include the examples required to reproduce the paper.
- Every topic has a `README.md`, a `VERIFICATION.md` with its scope and provenance, and a `Makefile` with `quick`, `check` and `replay` targets. The root `Makefile` runs these targets in every topic; CI runs `check` and `replay`.
- Accept only approved publication files. Keep private work, internal URLs and unrelated research history out of this repository.

## edition.json

Each edition has an `edition.json`; [Tag7](results/2-tag/papers/natural-halting/v1/edition.json) is the reference. It records the title, short label, date, authors with ORCID, a one-paragraph summary, the manuscript and supplements, the Lean imports, the main theorem and the declarations named in the paper, the formalization status, the proof commit the paper cites, the archives, the AI contribution statement and the license.

`formalization` is `full` when Lean proves the main claim of the paper with no unproved hypotheses beyond those the paper states. Otherwise it is `partial`, and `unformalized` says what Lean does not prove. A theorem that derives the main claim from an unproved premise is partial. CI checks that the fields are present, but cannot tell whether `full` is true: the statement review decides that. The edition tables and the release notes show the status.

The edition tables in the root, topic and paper READMEs and the topic table in `VERIFICATION.md` are generated from these files. Run `make indexes` after changing an `edition.json`; do not edit the tables between the `editions` markers by hand.

## Release

Every paper proves its main theorem in Lean, unless the author explicitly approves a partial formalization for that edition. The release pull request then states the approval and what is not proved. Every release pull request also has a line `Deep review:` with the author's decision, and the outcome and reviewed SHA if a review was run. A release is one pull request from a branch `publish/<topic>/<paper>-vN`:

1. **Proof commit.** Lean, toolchain and Lake files, reproducibility scripts and data. It builds on its own. Record its full SHA.
2. **Paper commit.** TeX and the PDF built after the proof commit, with a `Code and formal verification` section before the references that links to `https://github.com/nikat/ai-math-results/tree/<SHA>/results/<topic>`. Add `edition.json`, the edition README and regenerated indexes.

After the merge, a follow-up pull request adds the Zenodo DOI and, once submitted, the preprint identifiers to `archives` in `edition.json` and runs `make indexes`. Released TeX and PDF never change; a text change needs a new edition.

Never rebase the release branch or rewrite the proof commit once the paper cites it; merge `main` into the branch if needed. The release agent merges with **Create a merge commit**, the only merge method enabled, once both Verify jobs pass, the author has decided whether to run a deep review, any such review is finished without serious findings, and the author has approved the pull request on GitHub. The author can stop a release at any time. When the code a paper cites is already published, reuse that commit.

The merge commit keeps the cited proof commit in the history of `main` under the same SHA, so a release branch may be deleted after the merge. Before deleting any branch, check that every commit cited from it is reachable from `main` or a tag.

After the merge the [Release workflow](.github/workflows/release.yml) tags the merge commit `<topic>/<paper>-vN`, publishes a GitHub release from `edition.json`, which Zenodo archives with a DOI, and asks Software Heritage to archive the repository. Nobody creates tags or releases by hand.

## Checks

The [Verify workflow](.github/workflows/verify.yml) runs on every pull request; `main` accepts only pull requests that pass both jobs.

The [Approval workflow](.github/workflows/approval.yml) adds a third required check, `Author approval`. A pull request that adds an `edition.json` or changes this workflow waits until the author opens the run, chooses **Review deployments** and approves it. Every new commit needs a new approval. Other pull requests skip this check. Only the author approves: an agent never approves a run through the API or the browser, and never changes the `release-approval` environment or the branch protection to get past it.

| Job | Checks |
| --- | --- |
| Collection checks | English only; no private repository links, conversation links, local paths or credentials; valid `edition.json`; every topic has its README, VERIFICATION, Makefile and toolchain; relative links and anchors resolve; generated tables are current; TeX and PDF cite the recorded proof commit; a new edition stays within its topic; released TeX and PDF are unchanged; the cited proof commit is in the branch and its proofs are unchanged since |
| Lean proofs and checks | Each topic whose code the pull request changes builds from scratch; so does a topic with a new edition, or with a changed `lean`, `proof_commit`, `formalization` or `unformalized` field in an `edition.json`, even when no Lean file changes; other changes under `papers/`, such as DOIs and preprint identifiers, do not trigger a build, changes to the checks rebuild every topic (the approval and release workflows and `dependabot.yml` do not count), and every merge to `main` rebuilds all; no `sorry`; every `#print axioms` report and every main theorem uses only `propext`, `Classical.choice` and `Quot.sound`; every declaration in `edition.json` exists; the topic's `make check` and `make replay` pass |

Run `make collection` locally for the first job. These checks cover mechanics. The author and the release agent still confirm that each Lean statement says what the paper claims.
