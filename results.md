## Results

Some failures were one-line simple errors. Some seemed more
fundamental. It's impossible to tell the severity of the mistake
without attempting to repair them. All failures likely could have been
fixed with an agentic loop unless the problem from the dataset was
malformed because Lean has an incredible amount of detail in its
errors and warnings. Most warnings were disabled in the shipped
version of this repository to reduce noise as they are style, etc.,
issues that do not affect the validity of the proofs and we are
testing the mathematical ability, not the code formatting ability, of
LLMs.

Note that we decided to stop at 100 runs (a several day effort) so
every total below is also the percentage (e.g. 17 is also 17%). This
was an intentionally convenient stopping point.

### Lean Compilation Status

The nature of the experiment is binary: either it passes the Lean 4
compiler or it fails. We ignored the copious amounts of warnings and
style warnings and the high success rate meant that we decided to
limit ourselves to one run, with no attempts at fixing errors, so we
could run as many proofs as possible. Hence, any error meant failure
unless the error was in the prompt code from the dataset.

The number of the problem is the number in the jsonl file as loaded by
the Python library Polars, starting at 0 and going to 1376662. The
data set did contain duplicates, but for manually selected problems we
disregarded those and for randomly selected problems, the odds of
duplicates was incredibly low because we only had time and rate limits
to select 100 proofs from a data set of over a million in size.

**Failures (36)**: 4 16 42 70 90 100 110 128 140 170 190 210 250 290
1024 3072 6144 24576 32768 81246 98304 138258 180538 118295 205696
234527 371628 420524 448398 524288 663790 686163 689618 810433 818177
988280

**Successes (64)**: 1 2 3 6 7 11 20 25 35 50 60 80 120 130 160 180 200
220 230 240 256 270 512 2048 4096 8192 12288 16384 23671 49152 56716
65536 66534 109891 120651 131072 135904 157657 196608 225378 236799
262144 296088 321600 393216 401266 501256 567299 577975 657952 697361
710865 722440 726754 753312 765438 776835 786432 813118 860919 874721
927705 997074 1048576

### A Basic Analysis of Success Types

![A bar graph of programs grouped by lines of code and success/failure
state, with details explained in prose below.](Figure_1.png)

As we have no control over the dataset, we are not sure the intended
difficulty of each problem in the dataset. It was also too difficult
to measure the highly variable time taken for Gemini to solve the
problem and some of the stalls were almost certainly rate limiting
rather than Gemini taking more time to solve the problem. Hence, we
are forced to use lines of code in the final generated Lean proof as a
very imperfect proxy of the difficulty of the problem.

As can be seen, most files were under 100 lines. When in the 0-49 line
range, the success rate was better than 2:1, while in the 50-99 line
range, the success rate was closer to even, but still with more
successes than failures. Above 100 lines, there is insufficient data
to conclude much, but some surprisingly large proofs still managed to
have absolutely no errors, with the bucket of the largest line count
(300-349) being a 50/50 split of success/failure.

### Dataset Lean Bugs

There were some issues in the dataset, either because some of it was
machine generated and insufficiently checked or because Lean has
removed some deprecated functionality in the past year since the
dataset was created or both. These were trivial fixes and should not
alter the outcome of the experiment. (There are *many* deprecation
warnings that could cause similar problems in the future.)

Problems with the dataset's code (not the LLM's!) that required
commenting out one or two bad lines to either compile or fail in
Gemini's code portion (16): 2 3 11 128 180 200 210 290 1024 16384
138258 686163 810433 157657 401266 501256

Of these, there were 9 successful proofs (2 3 11 180 200 16384 157657
401266 501256) and 7 failures (128 210 290 1024 138258 686163 810433).

By contrast, 135904 required *inserting* a keyword ("noncomputable")
in the dataset's code to compile. This was done following the
instructions of the error.

In total, that means that there were **10 successful proofs** with the
dataset bugs fixed and **7 failures** in the subset of proofs with
broken Lean code. The bugs were fixed *after* Gemini generated its
portion of the Lean program so it's possible that these could have
negatively affected its performance. Time constraints and rate limits
means that we are unable to control for every factor, especially ones
that only became clear after the fact.

### Interesting cases

We encountered several interesting cases in our data.

- Gemini attempted to repair the prompted code of problems 81246,
  205696, and 448398, but those didn't compile. As we didn't write the
  dataset, it is unknown whether Gemini was making mistakes there or
  if the dataset was wrong. These were all announced in comments,
  following our prompt's instructions.
- Gemini repaired the prompted code in 65536, which passed. It is
  unclear if Gemini was correct or cheating as we lack the specialist
  knowledge to judge its course of action.
- Gemini attempted another significant repair of the prompted code
  in 118295. This was a very large proof for our results at 355 lines
  and, unsurprisingly, it did not compile.
- The rather lengthy problem code in 710865 required *significant*
  repair rather than just replacing a "sorry". It was able to repair
  it as described in the comment for that problem. Despite being one
  of the longer proofs at 171 lines, the generated proof was able to
  successfully compile, which is extremely impressive. However, again,
  it is beyond our ability to tell if it cheated in the redefinition
  to ensure a simpler problem that passes.
- Gemini decided, explaining in the comments, to prove the negation of
  the dataset's problem in: 240 (S), 250 (F), 196608 (S), 697361 (S).
  It's unclear if the dataset was mistaken or if it contains trick
  questions, but three of the four seem to have worked. It's, again,
  possible that Gemini's restatement of the problem to prove the
  opposite involves cheating somewhere because it's much harder to be
  sure about the veracity of these statements when Gemini decides to
  do something more advanced than prompted.
- 371628 (F) was similar to the above, where it provided a
  counterexample, while also being similar to the first category,
  where it attempted to significantly repair the prompted code.
  However, it failed to compile in the provided form despite the code
  appearing to be incredibly impressive.
- 663790 (F) only had a problem statement instead of including code.
  We tried it, anyway, and Gemini could not solve it given our
  one-shot criteria.

None of these cases were common enough to analyze quantitatively.

In short, these were **12 unusual proofs**, of which there were **7
failures** and **5 successes**. These could have been due to flaws in
the dataset or unusually difficult problems relative to the other
problems in the dataset and the unusual nature of these successes make
their actual validity more suspect than the other successes. As this
experiment was done over several days, there may have been more
notable proofs in the earlier runs that did not yet stand out as
unusual because this categorization is inherently qualitative.

## Notes for follow up

The trivial malformed code in the dataset likely could be detected and
corrected automatically in most cases as they generally just involved
commenting out imports that were broken. Imports, which are a separate
column in the dataset, don't need to be included at all, but in our
test run, Gemini tended to miss imports when asked to generate Lean 4
so avoiding imports is an imperfect solution.

A program could be written to make sure that Gemini did not alter the
dataset part of the code without commenting, where commenting is done
when it commented that it decided to prove the opposite of the
problem, etc. The small amount of proofs meant that we were slowly
reading them to make sure that they seemed reasonable, although we are
more familiar with Lean code than the mathematics being expressed and
Gemini might have been able to trick us.

Seeing which failed proofs are easily repairable was originally
intended to be a part of the project, but the initial success rate was
so high that we decided to use our time and rate limited access to
gather as many examples as we could with the one experiment.

As this is a public dataset, it's possible that Gemini was
specifically optimized to perform on this as a benchmark. Even if it
was, the success rate was not so particularly high as to make this a
useless benchmark.

Other models, especially open models, would be interesting to
benchmark in comparison. Additionally, finding a way to automate more
of the process and running many more proofs would be ideal.
