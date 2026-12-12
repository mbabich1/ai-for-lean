AI for Lean
===========

This repository is associated with an UMBC CMSC 671 Final Project.

This has the LLM prompts, Lean code, and Python code associated with
the paper as well as any other relevant artifacts.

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
`google-genai` library to interact with Gemini to generate Lean
proofs.
