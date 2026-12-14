import argparse

def parse_cmd_args():
    parser = argparse.ArgumentParser()
    parser.add_argument("path", help="the path to lean.jsonl or an equivalently-structured dataset")
    parser.add_argument("-n", "--start", help="the index n to start at")
    parser.add_argument("-c", "--count", help="how many consecutive entries to fetch")
    parser.add_argument("-p", "--prompt", help="optional path to prompt file")
    args = parser.parse_args()
    path = args.path
    n = args.start and int(args.start) or 0
    c = args.count and int(args.count)
    c = c or (c != 0 and 1)
    prompt = args.prompt
    if n < 0:
        raise ValueError(f"{n} is negative, but the start value must be non-negative")
    if c < 1:
        raise ValueError(f'{c} is zero or negative, but the item count must be positive')
    return path, n, c, prompt
