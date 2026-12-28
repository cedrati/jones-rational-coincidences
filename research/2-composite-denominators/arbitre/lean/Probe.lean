import Published
open Polynomial QRat
-- statements as written
#check @QRat.conjecture_1_2
#check @QRat.general
#print QRat.IsDen
-- hj never divides by zero for admissible digit lists (sanity: values)
example : hj [2,2,2,3] = 9/7 := by norm_num [hj]
example : hj [2] = 2 := by norm_num [hj]
-- independent value test: figure 2/7
theorem fig_2_7 : Sq (2/7) = 1 + X + 2*X^2 + 2*X^3 + X^4 := by
  refine (existsUnique_den _).unique (Sq_spec _) ⟨1, [2, 2, 2, 3], by simp, by simp, by norm_num [hj], ?_⟩
  simp [col, Mneg, qint, Finset.sum_range_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  ring
-- a negative fraction through the shift: S_{-5/7} = S_{2/7}
example : Sq (-5/7) = Sq (2/7) := by
  have := Sq_add_int (-5/7) 1; norm_num at this; rw [neg_div]; exact this.symm
-- a deliberately wrong value must fail (expect an error here)
theorem wrong : Sq (2/7) = 1 + X + X^2 + 2*X^3 + X^4 := by
  refine (existsUnique_den _).unique (Sq_spec _) ⟨1, [2, 2, 2, 3], by simp, by simp, by norm_num [hj], ?_⟩
  simp [col, Mneg, qint, Finset.sum_range_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  ring
