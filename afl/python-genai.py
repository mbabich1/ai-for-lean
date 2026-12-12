import load_data
from google import genai
from dotenv import load_dotenv
import os
import argparse

GEMINAI_MODEL = "geminai-3.5-flash"

def arugmnet_parser():
    parser = argparse.ArgumentParser()
    parser.add_argument("path", help="the path to lean.jsonl or an equivalently-structured dataset")
    parser.add_argument("-n", "--start", help="the index n to start at")
    parser.add_argument("-c", "--count", help="how many consecutive entries to fetch")
    parser
    args = parser.parse_args()
    path = args.path
    n = args.start or 0
    c = args.count or 1
    return path, n, c

def prompt_with_lean(client):
    path, n, c = arugmnet_parser()
    problem_subprompt = load_data.load_rows_into_subprompt(path, n, c)
    interaction = client.interactions.create(
        model=GEMINAI_MODEL,
        input=problem_subprompt
    )
    print(interaction.output_text)

def prompt_k_shot(client):
    problem_subprompt = load_data.main()
    interaction = client.interactions.create(
            model=GEMINAI_MODEL,
            input=problem_subprompt
        )
    print(interaction.output_text)

if __name__ == "__main__":
    # getting geminai api key
    load_dotenv()
    client = genai.Client(api_key=os.environ["GEMINAI_API_KEY"])

    # lean problem prompt and k shot prompting
    prompt_with_lean(client)
    prompt_k_shot(client)