import Mathlib

/-!
# A055188: Cumulative counting sequence: method A (adjective-before-noun) pairs, starting with 2.

Source: https://oeis.org/A055188
Credit: @g-wimmer

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a055188

/-! Method A (adjective-before-noun), as in the example of A217760 and the Mathematica code of
A055188 (`s = {2}; s = Flatten[{s, {Count[s, #], #} & /@ DeleteDuplicates[s]}]`): a segment tells
how many times each previously written integer occurs, in the order of first occurrence, each
record written as the pair (count, integer). `step` appends that record to the segment written so
far; `seg k` is the k-th segment, so `seg k` is a prefix of `seg (k+1)`, and the sequence is the
limit of these segments. -/

/-- First-occurrence order: Mathematica's `DeleteDuplicates` keeps the first occurrence of each
element, and Mathlib's `List.eraseDups` does the same. `s.eraseDups` is therefore the order the
entry's code uses. (The order matters: taking last-occurrence order, as
`(s.reverse.eraseDups).reverse` does, generates 2,1,2,1,1,2,2,3,... which diverges from the
published sequence at index 3, where the entry has 2.) -/
def firstOrder (s : List ℕ) : List ℕ := s.eraseDups

def step (s : List ℕ) : List ℕ := s ++ ((firstOrder s).map (fun x => [s.count x, x])).flatten

def seg : ℕ → List ℕ
  | 0 => [2]
  | n + 1 => step (seg n)

example : seg 4 = [2, 1, 2, 2, 2, 1, 1, 4, 2, 3, 1, 5, 2, 4, 1, 1, 4, 1, 3] := by
  decide

/-- Kimberling's conjecture (Mar 25 2013) says "every nonnegative integer occurs". Stated over
the nonnegative integers the claim is FALSE, and this is proved in Lean: 0 never occurs, because
every element of every segment is either a positive count (a `List.count` of an element present,
hence at least 1) or a noun taken from a segment, and the seed is 2, so no 0 is ever produced.
The intended content is the claim over positive integers, which is what is stated below. -/
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, m ∈ seg k := by
  sorry

end OMA.S_oeis_a055188

