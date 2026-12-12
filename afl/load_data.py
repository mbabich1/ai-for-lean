import polars as pl

import argparse

# TODO: take a list of indices, .shuffle(seed=1234) them, take the head of the
# list (say 500), and then sort them to sample from the proofs? or some other
# way of obtaining a shuffled range of proofs in a way where the proofs
# selected are reproducable.

def create_problem_subprompt(df, i):
    return f"---\n\nThe problem statement is as follows:\n\n"\
           f"{df['problem'][i]}\n\n"\
           f"The incomplete Lean 4 code, with one or more \"sorry\", "\
           f"all of which MUST be replaced, is as follows:\n\n"\
           f"```lean\n{df['lean_header'][i]}\n\n"\
           f"{df['formal_statement'][i]}\n```\n"

def load_rows_into_subprompt(path, n, c):
    # Note that it's a lf (lazy frame), not a df. The file is huge.
    lf = pl.scan_ndjson(path)
    selection = lf.slice(n, c).collect()
    problem_subprompt = ''
    for i in range(selection.shape[0]):
        problem_subprompt += '\n'
        problem_subprompt += create_problem_subprompt(selection, i)
    return problem_subprompt

# TODO: Add prompt(s) to the file, including the potential to K-shot (1 or 3?)
# with already-checked proofs to see if it improves output. (The proofs would
# need their indices stored so that they are not paired with themselves.)
def main():
    """
    The direct command line entry point to this file.

    Usage examples:

    python load_data.py ../lean.jsonl

    python load_data.py ../lean.jsonl -n 42

    python load_data.py ../lean.jsonl -n 1 -c 2
    """
    parser = argparse.ArgumentParser()
    parser.add_argument("path", help="the path to lean.jsonl or an equivalently-structured dataset")
    parser.add_argument("-n", "--start", help="the index n to start at")
    parser.add_argument("-c", "--count", help="how many consecutive entries to fetch")
    parser
    args = parser.parse_args()
    path = args.path
    n = args.start or 0
    c = args.count or 1
    print(f'From {path} at index {n} loading {c} problems(s)...')
    print(load_rows_into_subprompt(path, int(n), int(c)))

if __name__ == "__main__":
    main()
