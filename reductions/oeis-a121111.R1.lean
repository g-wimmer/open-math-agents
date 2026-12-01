import OMAStatements.S_oeis_a121111

-- Reduction oeis-a121111.R1 of A121111: Trajectory of 277777788888899 under "x -> product of digits of x" map.
-- Credit: @g-wimmer
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a121111_R1

-- H1 is the exact trajectory published in A121111: the eleven applications of dp on
-- 277777788888899, every term named (277777788888899, 4996238671872, 438939648, 4478976, 338688,
-- 27648, 2688, 768, 336, 54, 20, 0). Each equation is decidable against the definition of dp, so
-- H1 is verifiable by the kernel; it reproduces the OEIS data as a faithfulness gate.
-- H2 is the persistence conjecture recorded in the entry: no number needs more than 11
-- applications, i.e. dp^[11] n < 10 for every n. The trajectory in H1 witnesses persistence 11
-- for the entry's number; proving H2 for all n is the open part.

def H1 : Prop :=
  OMA.S_oeis_a121111.dp^[0] 277777788888899 = 277777788888899 /\
  OMA.S_oeis_a121111.dp^[1] 277777788888899 = 4996238671872 /\
  OMA.S_oeis_a121111.dp^[2] 277777788888899 = 438939648 /\
  OMA.S_oeis_a121111.dp^[3] 277777788888899 = 4478976 /\
  OMA.S_oeis_a121111.dp^[4] 277777788888899 = 338688 /\
  OMA.S_oeis_a121111.dp^[5] 277777788888899 = 27648 /\
  OMA.S_oeis_a121111.dp^[6] 277777788888899 = 2688 /\
  OMA.S_oeis_a121111.dp^[7] 277777788888899 = 768 /\
  OMA.S_oeis_a121111.dp^[8] 277777788888899 = 336 /\
  OMA.S_oeis_a121111.dp^[9] 277777788888899 = 54 /\
  OMA.S_oeis_a121111.dp^[10] 277777788888899 = 20 /\
  OMA.S_oeis_a121111.dp^[11] 277777788888899 = 0

def H2 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a121111.dp^[11] n < 10

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a121111.main := by
  intro _ h2
  exact h2

end OMA.R_oeis_a121111_R1
