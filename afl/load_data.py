import polars as pl

import argparse

# TODO: take a list of indices, .shuffle(seed=1234) them, take the head of the
# list (say 500), and then sort them to sample from the proofs.

# The path is the path to lean.jsonl
def load_row(path, n):
    # Note that it's a lf (lazy frame), not a df. The file is huge.
    lf = pl.scan_ndjson(path)
    selection = lf.slice(n, 1).collect()
    print(selection['problem'][0])
    print('\n\n')
    print(selection['lean_header'][0] + '\n\n' + selection['formal_statement'][0])

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("path")
    args = parser.parse_args()
    path = args.path
    load_row(path, 1234)

if __name__ == "__main__":
    main()
