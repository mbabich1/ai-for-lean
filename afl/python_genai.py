import load_data
from google import genai
from dotenv import load_dotenv
import os
from args import parse_cmd_args

GEMINI_MODEL = "gemini-3.5-flash"

def prompt_with_lean(client):
    path, n, c = parse_cmd_args()
    if c != 1:
        raise ValueError('Only one item is supported here for now.')
    # print(f'{path} {n} {c}')
    problem_subprompt = load_data.load_row_as_subprompt(path, n)
    print(problem_subprompt)
    interaction = client.interactions.create(
        model=GEMINI_MODEL,
        input=problem_subprompt
    )
    print(interaction.output_text)

def prompt_k_shot(client):
    problem_subprompt = load_data.main()
    interaction = client.interactions.create(
            model=GEMINI_MODEL,
            input=problem_subprompt
        )
    print(interaction.output_text)

def get_gemini_api_key():
    load_dotenv()
    return genai.Client(api_key=os.environ["GEMINI_API_KEY"])

if __name__ == "__main__":
    # getting gemini api key
    client = get_gemini_api_key()

    # lean problem prompt and k shot prompting
    prompt_with_lean(client)
    # prompt_k_shot(client)
