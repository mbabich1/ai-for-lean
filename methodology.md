## Methodology

### Initial investigations

We learned the Lean 4 programming language through [the Natural Number
Game](https://adam.math.hhu.de/g/leanprover-community/nng4) tutorial,
which is one of [the recommended learning resources on the Lean
language website](https://lean-lang.org/learn/). This helped us
understand the nature of the Lean language, which is presenting a
series of steps to confirm the equivalence of mathematical statements
to prove some formal mathematical theorem through passing the type
system and successfully compiling a program. This was not mentioned in
the paper as it was not relevant to the results other than the fact
that we had a basic understanding of Lean code so we could read and
attempt to debug what was going on in both the dataset and generated
Lean code. As the scope of this course is AI, rather than proof
assistant software, we admit only basic knowledge in the programming
language involved, which means that some of the alleged successes
could be trickery on the part of Gemini, particularly in the
unusual/interesting proofs that we note in our results. We also have
no control over the dataset, which may have had flaws or intentional
trick questions, particularly in the problems that Gemini decided were
not properly stated.

First, we needed to explore what was actually doable in the scope of
the project's time and budget constraints. As a demonstration of these
initial investigations, we have preserved some artifacts:
[pyth.md](pyth.md), [pyth-explain.md](pyth-explain.md), and
[pyth-debug.md](pyth-debug.md) as well as the files
[Sqrt2FirstTry.lean](AiForLean/Sqrt2FirstTry.lean),
[PythFirstTry.lean](AiForLean/Pyth.lean), and
[PythSecondTry.lean](AiForLean/PythSecondTry.lean). These are requests
for a proof that the square root of 2 is irrational and multiple
proofs of the Pythagorean theorem. The latter showed that having
multiple proofs in one file was a bad idea for our desire to
categorize the compilation of the proofs as success/fail binary
outcomes. At this point, we were still considering using Wikipedia
[list of mathematical
proofs](https://en.wikipedia.org/wiki/List_of_mathematical_proofs) as
a data source.

However, it became clear that we needed to focus on the objectively
verifiable part of the task (i.e. what the Lean compiler says) to
obtain quantitative data, especially after we found a substantial
dataset of nontrivial theorems that were already formally encoded in
Lean.

For using the dataset, we tried running the Gemini API, within the
successfully configured Python venv, as follows:

```bash
python afl/python_genai.py lean.jsonl -n 0 -c 1
```

However, the result was extremely slow to arrive and the unpaid rate
limits were extremely low because Google wants users to either use the
chat interface or one of its approved tools, such as the Antigravity
IDE or Colab notebooks. This meant that we had to mostly abandon a
programmatic approach, primarily using our code to parse and obtain
one entry from the extremely large `lean.jsonl` file, which at over 27
GB is too large to fit into memory on most machines.

### The main experiment

We used the [Nvidia
Nemotron-Math-Proofs-v1](https://huggingface.co/datasets/nvidia/Nemotron-Math-Proofs-v1)
dataset from Hugging Face. This is an extremely large dataset. Hugging
Face says that it is 29.5 GB, but locally it appears as 27.5 GB.
Hugging Face estimates it at 926,573 rows, but a local `wc -l` on the
newline-separated "JSON L" file says that `lean.jsonl` contains
`1376663` entries. As the Gemini API usage wasn't going to work and
the process did involve some manual work to look at the results and
attempt a compilation, there was absolutely no way to cover a
substantial amount of the dataset in the time and budget limitations
of the project.

From this point onward, we focused on one prompt, with one problem at
a time, and used pasting into the chat interface and retrieving a file
from that chat interface. This prompt, which needs to run inside of
the properly configured venv, was as follows:

```bash
python afl/load_data.py lean.jsonl -n 697361 -p main_prompt.md
```

The number above was the last number, randomly selected, which we used
to reach 100 generated proofs.

This generates a proof statement. The above produces the following,
except without the backslashes before the formatting around lean code
block, which had to be inserted because this explanation is itself
inside of a markdown file:

```
Generate one Lean 4 program that proves the problem with the problem statement provided below. If possible, do not directly use a rule available that proves it in one line or in some other trivial way because this is a test of the ability to reason mathematically. Replace sorry with the generated Lean program. Put all of your output inside of the Lean 4 markdown block instead of having prose commentary outside of the code.
---

The problem statement is as follows:

Prove that a graph containing more paths of length 2 than $\binom{n}{2}$ (where $n$ is the number of vertices) must contain a cycle of length 4.

The incomplete Lean 4 code, with one or more "sorry", all of which MUST be replaced, is as follows:

\```lean
import Mathlib
import Aesop
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open SimpleGraph

theorem problem_532158 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (paths : ℕ)
    (h : paths > (Fintype.card V) * ((Fintype.card V) - 1) / 2) :
    ∃ a b c d : V,
      a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a ∧
      a ≠ c ∧ b ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by sorry
\```
```

We noticed from earlier test runs that if we did not specify "Lean 4",
then Gemini could get confused and consider that the problem code
might be using Lean 3. We also told the LLM to avoid trivial solutions
if possible because Gemini had admitted to taking technically valid
trivial answers, such as providing 0, which we did not think was the
intent of the dataset's problems. Finally, we told the LLM to specify
any commentary inside of a Lean Markdown block within its chat
response, but the end result was that the chat interface generated
Lean files in the response instead of a markdown chat response with a
Lean code block. We chose not to update the prompt for consistency
even though we wound up producing Lean files instead of a
Markdown-formatted response. Gemini still understood our instructions
and sometimes left comments inside of the code, but far fewer than
expected except when it encountered unusual problems, as we go into in
the [results.md](results.md) file.

At this point, it can be pasted into the Gemini chat interface, with
"Neon Medium" selected as the model, and the resulting file is saved
into [AiForLean/Gemini697361.lean](AiForLean/Gemini697361.lean).
Additionally, the line `import AiForLean.Gemini697361` is added to the
[AiForLean.lean](AiForLean.lean) project file. Due to the nature of
LLMs, the generated proof will be different and may have a different
success/failure outcome than our measured outcome. As we had a very
large dataset to cover and barely had the time to scratch the surface
of this dataset, running the same proof repeatedly, perhaps with
different prompts, was not part of the scope of our experiment.

Rate limits were reached, even via the non-API-driven chat interface.
Sometimes instead of being rate limited, we were automatically
downgraded from "Neon Medium" to some other setting, such as ordinary
"Neon", "Hydrogen Hard", or "Auto". Sometimes this downgrading was
announced and sometimes it was not. Either way, it has hard to notice
and the downgraded model persists, which might have impacted several
consecutive runs before it was corrected. It does not seem to have had
any impact on the quality of the results, but there is insufficient
data to compare the performance of Neon and Hydrogen.

If the newly added proof fails, then there is a Lean compilation
failure. If there is a Lean compilation failure, then the proof is
commented out. Some proofs conflicted with names in other proofs, in
which case, successful proofs had to be commented out, such as the
line `-- import AiForLean.Gemini7 -- successful but conflicts with 6`.
The other commented out proofs were failures. If the error message was
code that was part of the prompt from the dataset (such as a broken
`import`), then a trivial repair was made, almost always just
commenting out a line, because we were evaluating Gemini and not the
dataset. If a trivial repair could not be made to the Lean code prompt
that the dataset provided us, we would have had to throw out that run,
but that never happened.

Note that unless your Lean setup downloads precompiled files for
Mathlib, the first run can take an hour even though subsequent runs
are less than a minute. All instructions online to configure Lean
assume VS Code as the editor, but one of us was able to use [emacs
with the nael mode](https://codeberg.org/mekeor/nael). The
installation instructions for Lean are
[here](https://lean-lang.org/install/) and [manual instructions are
here](https://lean-lang.org/install/manual/). Our configuration turned
off warnings because the Lean compiler is extremely pedantic on
formatting and other small code quality issues and we are testing the
ability to write valid proofs in one try rather than the ability to
correct style issues. A few warnings could not be suppressed because
each had their own flag to disable.

As mentioned earlier, the files as presented in this repo should
successfully compile because we commented out the ones that failed. It
was not obvious how to modify the automatically generated Lean project
skeleton to support multiple different projects in one git repository
so we did not have the time to create a separate project consisting of
everything that fails. You can individually uncomment the failing
files to confirm that they fail. It's possible that some of those are
somehow valid in earlier versions of Lean.

The entire experiment can be reproduced by going through the import
list in [AiForLean.lean](AiForLean.lean) in order, just replacing the
number after the `-n` in the python script that we provided.

We only used random numbers (with random numbers obtained via the
[random.org](random.org) random number generator) for the final 43
proofs in the file. If we were to run it again, we would likely use
random numbers for the entire thing, but we began this portion of the
experiment through an exploratory process like in the first section,
but we were limited by the incredibly slow, and rate limited, nature
of interacting with Gemini and hence could only produce 100 generated
proofs in the time required. However, we did learn from the initial
nonrandom selection because we figured out some issues in the dataset
through nonrandom exploration, such as it being a semi-supervised
dataset with some labeled data (existing machine generated proofs),
with repeated data entries in consecutive rows when multiple different
labels (existing machine generated proofs) existed for that problem
statement. This means that the main issue is simply not having enough
time to cover the substantial dataset that we had discovered.

Various states of the process described above can be seen in the
[screenshots](screenshots) directory.
