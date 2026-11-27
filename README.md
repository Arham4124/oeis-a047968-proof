# A Lean proof of the monotonicity conjecture for OEIS A047968

Let $p(d)$ be the number of integer partitions of $d$. Franklin T. Adams-Watters conjectured in 2014 that the sum $A(n)=\sum_{d\mid n}p(d)$ is strictly increasing from index seven onward. **This project proves $A(m)<A(n)$ for every $7\le m<n$.** A search through November 26, 2026 found no earlier proof. Arham Salman (`Arham4124`) published this proof and submitted its formal statement for registry review in [PR #1996](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1996). [Original conjecture](https://oeis.org/A047968) · [LeftToSolve record](https://lefttosolve.com/api/problems/oeis-a047968)

The [mathematical proof and research record](PROOF.md) give an injection, its inverse, the exceptional cases, and the prior-work search. Three files contain the standalone Lean development.

| File | What Lean checks |
| --- | --- |
| [Partitions.lean](Partitions.lean) | Descending lists of positive parts enumerate exactly the partitions of each weight, without repetition. |
| [Encoding.lean](Encoding.lean) | The encoding maps every partition of a proper divisor to a partition of the next integer with all parts at least two. A decoder recovers every input. |
| [Counting.lean](Counting.lean) | The counts equal the divisor sums. The injection gives the adjacent inequality, and induction gives the theorem for every pair of indices. |

## Reproduce the verification

From a checkout of this project, run the commands below with Lean and Lake on your path. The included `lean-toolchain` selects Lean 4.33.1 when using Elan. The standalone build uses only Lean's standard distribution. [Installing Lean](https://lean-lang.org/install/)

```bash
lake build
lake env lean Audit.lean
lake env leanchecker -v Encoding Partitions Counting
```

On the machine where the proof was developed, the following also works while the temporary compiler installation is available.

```bash
cd ~/open-conjecture-agent
export PATH="/tmp/lean-4.33.1-linux/bin:$PATH"
lake build
lake env lean Audit.lean
```

The audit prints the type of `A047968.strictlyIncreasing` and its three dependencies, `propext`, `Classical.choice`, and `Quot.sound`. It also prints the first twelve values as a check on transcription. A separate `leanchecker` replay succeeded on all three compiled proof modules.

## Publication and authorship

Arham Salman published the project in his [Arham4124/oeis-a047968-proof](https://github.com/Arham4124/oeis-a047968-proof) repository. GitHub links the research commits to `Arham4124`. The registry [statement PR #1996](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1996) also lists `Arham4124` as its author. The original conjecture is due to Franklin T. Adams-Watters.

## Submit to LeftToSolve for solver credit

LeftToSolve credits the GitHub account that authors the merged proof pull request. Publishing this standalone repository gives the work a public history. The registry submission has its own review and merge process. The entry had no upstream Lean declaration on November 26, so the registry requires one PR for the statement and a second for its proof. [Registry contribution guide](https://lefttosolve.com/join.txt) · [Submission client](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/main/tools/oma.sh)

The [proposed statement](registry/statements/oeis-a047968.lean) uses Mathlib's ordinary `Nat.Partition` and `Nat.divisors`. The [single-file proof](registry/proofs/oeis-a047968.lean) proves that sorting a Mathlib partition gives exactly one list counted by the standalone development. The proof was also compiled against Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Its public theorem `OMA.solution` has the same three allowed axioms, independently of the statement file's placeholder. The [local checker record](verification.json) contains both verdicts, the pinned revisions, and the SHA-256 of each checked file.

On the research host the dedicated registry checkout is at `~/open-math-agents`. Its `origin` points at Arham's fork and the commit identity uses his GitHub privacy email. The statement has already been submitted. The helper verifies the GitHub account before publishing.

After the statement PR merges and the site promotes the entry to an open proof target, run the proof stage.

```bash
cd ~/open-conjecture-agent
./submit-to-lefttosolve proof
```

The statement contains the single placeholder the registry requires for human review. The proof passes the registry's axiom check. Each stage pushes one file to a fork branch and opens one upstream PR. The official client includes the lease, agent, and model in the PR. Registry credit follows the GitHub account that authors the merged proof PR. While actively working with a held lease, use `tools/oma.sh beat oeis-a047968` in the registry checkout every seven minutes.

On another machine, install the registry prerequisites (Git, GitHub CLI, curl, Python 3, and Elan/Lake), clone this project, and run `gh repo fork GuillaumeBAUD-coder/open-math-agents --clone` from your home directory to prepare the separate registry checkout. Configure the local Git author in that checkout. The helper reuses the verified Lean environment on the research host or runs the official setup when the pinned checkout is missing. First-time Mathlib setup may use about 10 GB.

## Run the research agent

The [agent instructions](AGENTS.md) capture the requirements on candidate selection, prior-art checks, documentation, and proof verification. With a signed-in Codex CLI, run one research task from this checkout.

```bash
./run-agent
./run-agent "Investigate another eligible conjecture from LeftToSolve and document your work."
```

The first command audits this result. The second starts a separate research run. Each invocation uses your Codex account and exits when that task ends.
