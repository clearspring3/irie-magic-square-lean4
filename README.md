# Additive patterns in normal magic squares

Lean 4 proofs of two special cases of [Tatsunori Irie’s question](https://mathoverflow.net/questions/519933). **The unrestricted conjecture remains open in this project.** No priority claim is made.

## Results

* **Order three.** The middle row forms a strict arithmetic progression after reversing it if necessary. Write T for the magic sum and c for the centre. The two outer rows minus the middle column give the sum of the four corners minus c, equal to T. The two diagonals give the corner sum plus 2c, equal to 2T. Thus T = 3c. Injectivity makes the endpoints distinct.
* **Every order at least four with constant opposite-pair sums on the main diagonal.** Positions 0, n−1, 1 and n−2 give four distinct entries with equal pair sums. This covers associative magic squares and only requires the diagonal hypothesis.
* The theorem `Mathoverflow519933.associative_case` combines the two arguments for all orders at least three under that hypothesis.

The original author reports checking orders 3 through 9. Related work includes [partition and exact-cover arguments](https://github.com/lean4human/L4H-20261226-195350-0A37-IrieMagicSquarePatterns/issues/2) and [affine-digit rows](https://github.com/lean4human/L4H-20261226-195350-0A37-IrieMagicSquarePatterns/pull/3). These proofs do not rely on those computations.

## Verification

Use Lean 4.36.0 with Mathlib pinned by the manifest.

```sh
lake exe cache get
lake --wfail build Solution
lake env lean Audit.lean
lake build Challenge
```

The solution imports [IrieMagicSquare.lean](IrieMagicSquare.lean). Each audited declaration depends only on propext, Classical.choice and Quot.sound. The three intentional placeholders in Challenge.lean are for statement comparison only. The solution never imports Challenge. No Palomar acceptance or independent review is claimed.

## Attribution

Definitions adapted from [Google DeepMind Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/374e25f372e307c1ba4b994f8cceec6167619b39/FormalConjectures/Mathoverflow/519933.lean), Apache 2.0. Lean proofs prepared with OpenAI Codex assistance.
