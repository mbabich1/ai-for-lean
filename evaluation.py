import matplotlib.pyplot as plt
import numpy as np

code_lines = [68, 174, 61, 80, 26, 28, 17, 59, 21, 17, 41, 339, 42, 16, 48, 57, 39, 40, 33, 27, 226, 31, 116, 34, 109, 52, 60, 71, 99, 25, 17, 86, 94, 31, 32, 79, 40, 137, 45, 66, 72, 103, 39, 51, 21, 30, 127, 334, 99, 35, 34, 46, 268, 44, 31, 355, 52, 15, 29, 55, 78, 116, 42, 158, 35, 201, 75, 46, 25, 38, 190, 42, 40, 56, 57, 24, 27, 17, 42, 63, 56, 74, 192, 76, 171, 33, 47, 50, 30, 25, 44, 69, 15, 101, 87, 39, 60, 43, 54, 60]
success = [1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1]
bins = [0, 50, 100, 150, 200, 250, 300, 350]

# success rate bar graph
success_counts, _ = np.histogram(
    code_lines, bins=bins, weights=success
)
total_counts, _ = np.histogram(code_lines, bins=bins)
success_rate = np.divide(
    success_counts,
    total_counts,
    out=np.zeros(len(total_counts), dtype=float),
    where=total_counts != 0
)

labels = [
    f"{bins[i]}-{bins[i+1]-1}"
    for i in range(len(bins)-1)
]

plt.bar(labels, success_rate * 100)
plt.xlabel("Number of Lines of Code")
plt.ylabel("Success Rate (%)")
plt.title("Success Rate by Number of Lines of Code")
plt.ylim(0, 100)
plt.show()

# success and failure rates on all
success_code = []
failure_code = []
for i in range(len(code_lines)):
    if success[i] == 1:
        success_code.append(code_lines[i])
    else:
        failure_code.append(code_lines[i])

success_counts, _ = np.histogram(success_code, bins=bins)
failure_counts, _ = np.histogram(failure_code, bins=bins)
fig, ax = plt.subplots()
x = np.arange(len(labels))
width = 0.4

ax.bar(x - width/2, success_counts, width, label="Success")
ax.bar(x + width/2, failure_counts, width, label="Failure")

ax.set_xticks(x)
ax.set_xticklabels(labels)
ax.set_xlabel("Number of Lines of Code")
ax.set_ylabel("Number of Proofs")
ax.set_title("Number of Lines of Code by Failure and Success")
ax.legend()

plt.tight_layout()
plt.show()