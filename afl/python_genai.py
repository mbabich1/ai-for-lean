import load_data
from google import genai
from dotenv import load_dotenv
import os
from args import parse_cmd_args

GEMINAI_MODEL = "geminai-3.5-flash"

def prompt_with_lean(client):
    path, n, c = parse_cmd_args()
    print(f'{path} {n} {c}')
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
