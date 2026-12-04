# Carter case 4: reduction to a numeric CNF
The top-level module is CaseFourGeometryResult.lean. Both conclusions assume that Carter's case-4 CNF has no satisfying assignment. The module does not establish unsatisfiability. No LRAT files are needed to check the geometric implication.

Use a Linux environment with Lean 4.33.1, Python 3, Git, and Bash. Prepare the dependency checkouts first:

    git clone https://github.com/google-deepmind/formal-conjectures.git
    git -C formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
    (cd formal-conjectures && lake exe cache get && lake build FormalConjecturesUtil)
    git clone --filter=blob:none --no-checkout https://github.com/lefttosolve2/open-math-agents.git
    git -C open-math-agents checkout --detach d4459b38ee0f2bab816450c2b02306eaa234be4f

Run bash verify.sh /path/to/formal-conjectures /path/to/open-math-agents from the unzipped directory. The script compiles the registered catalogue parent and then the included Lean sources in dependency order. The final module prints the axioms of its two theorems. The audit should list only propext, Classical.choice and Quot.sound.
