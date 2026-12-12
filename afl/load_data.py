import polars as pl

import argparse

# TODO: take a list of indices, .shuffle(seed=1234) them, take the head of the
# list (say 500), and then sort them to sample from the proofs? or some other
# way of obtaining a shuffled range of proofs in a way where the proofs
# selected are reproducible.

def create_problem_subprompt(df, i):
    return f"---\n\nThe problem statement is as follows:\n\n"\
           f"{df['problem'][i]}\n\n"\
           f"The incomplete Lean 4 code, with one or more \"sorry\", "\
           f"all of which MUST be replaced, is as follows:\n\n"\
           f"```lean\n{df['lean_header'][i]}\n\n"\
           f"{df['formal_statement'][i]}\n```\n"

def create_dataframe(path, n, c):
    """
    Turns a lazyframe (lf) of the whole file into a dataframe (df)
    the specified range of size c starting at n from the file at path
    """
    # Note that it's a lf (lazy frame), not a df. The file is huge.
    lf = pl.scan_ndjson(path)
    return lf.slice(n, c).collect()

def load_rows_into_subprompt(path, n, c):
    """
    Creates an appended string of c entries starting at n from the
    file at path
    """
    df = create_dataframe(path, n, c)
    problem_subprompt = ''
    for i in range(df.shape[0]):
        problem_subprompt += '\n'
        problem_subprompt += create_problem_subprompt(df, i)
    return problem_subprompt

def load_rows_into_subprompt_list(path, n, c):
    """
    Creates a Python list of c entries starting at n from the file at
    path
    """
    df = create_dataframe(path, n, c)
    return [create_problem_subprompt(df, i) for i in range(df.shape[0])]

def load_row_as_subprompt(path, n):
    """
    Creates one subprompt from the file at path for entry n
    """
    df = create_dataframe(path, n, 1)
    return create_problem_subprompt(df, 0)

# TODO: The full prompts and the k-shot examples (1 or 3 already-verified
# proofs# distinct from the selected proofs); they might belong in another file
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
    n = args.start and int(args.start) or 0
    c = args.count and int(args.count) or 1
    print(f'From {path} at index {n} loading {c} problems(s)...')
    print(load_rows_into_subprompt(path, n, c))
    # print(load_rows_into_subprompt_list(path, n, c))
    # print(load_row_as_subprompt(path, n))

if __name__ == "__main__":
    main()
