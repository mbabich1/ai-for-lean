AI for Lean: A Repository for Investigating Large Language Model Generation of Lean Proofs
==========================================================================================

This repository is associated with an UMBC CMSC 671 Final Project,
whose paper is titled "Investigating Large Language Model Generation
of Lean Proofs". This is a project by Michael Babich and Elizabeth
Samotyj.

This repository the LLM prompts, Lean code, and Python code associated
with the paper as well as any other relevant artifacts and
documentation.

To give a small taste of what this project is doing, here is an image
that demonstrates Gemini Neon 4 Medium completing a proof from our
dataset, numbered 567299 in the dataset (but 65956 inside of its own
code). This particular proof successfully compiles. The header was not
included in the screenshot to save space: Note that all of the actual
proving is done by the LLM and the dataset is only providing a
formalization of the problem statement.

![An incomplete Lean proof with "sorry", which is then filled in
below. This is Gemini567299.lean in our code.](lean-proofs-1.png)

There are two projects in this directory: the Lean files in
`AiForLean` and the Python files in `afl`. The Python files assume the
presence of the `lean.jsonl` file from [the Hugging Face Nvidia
Nemotron-Math-Proofs-v1](https://huggingface.co/datasets/nvidia/Nemotron-Math-Proofs-v1/tree/main/data)
dataset of Lean proofs. This file is very large so obtaining the file
from the browser was found to be the most effective method rather than
one of the programmatic methods, but that means that our script needs
to know the path to `lean.jsonl`.

To set up the Python side of the project in a `venv`, once inside of
the base directory (the same as this file), run:

```bash
python -m venv .venv
source .venv/bin/activate
pip install --editable .
```

This will fetch the dependencies. This project uses Polars for the
dataframes because of the large size of `lean.jsonl` and uses the
`google-genai` library to interact with Gemini to generate Lean proofs
through the API. The code was not fully developed because of extremely
aggressive rate limiting, but could be further explored for a longer
term project.

Additionally, the prompt can be generated directly. This avoids rate
limits by copying and pasting into the chat web interface.

Inside of the venv and while in the same directory as this README
file, this can be done as follows:

```bash
python afl/load_data.py lean.jsonl -n 1234 -p main_prompt.md
```

Replace "prompt.md" with whichever prompt you are using and 1234 with
whichever number proof you want to provide, ideally from a random
list. We wound up using [random.org](https://random.org/) for random
numbers because we did not need a programmatic solution because
running things through the chat interface was *slow*.

Some Markdown files provide supplementary details as the LaTeX paper
is very short:

**A discussion of the results is located in [results.md](results.md)**

**A lengthy discussion of what we did, which should be sufficient to
reproduce our results, is located in
[methodology.md](methodology.md)**
