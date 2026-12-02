import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1

-- Reduction Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H4.R1 of step Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H4
-- Credit: @gw2dzs2c2b-oss

/-!
Case split on the colours of the positions where a search with unit propagation first branches;
each hypothesis is the step with the colours of one or two more positions fixed.
-/

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 114) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 114 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 217 103) = false →
    r (Fin.ofNat 217 107) = false →
    r (Fin.ofNat 217 101) = true →
    r (Fin.ofNat 217 115) = false →
    r (Fin.ofNat 217 121) = false →
    r (Fin.ofNat 217 123) = false →
    r (Fin.ofNat 217 119) = false →
    r (Fin.ofNat 217 131) = false →
    r (Fin.ofNat 217 125) = true →
    r (Fin.ofNat 217 139) = true →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 114) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 114 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 217 103) = false →
    r (Fin.ofNat 217 107) = false →
    r (Fin.ofNat 217 101) = true →
    r (Fin.ofNat 217 115) = false →
    r (Fin.ofNat 217 121) = false →
    r (Fin.ofNat 217 123) = false →
    r (Fin.ofNat 217 119) = false →
    r (Fin.ofNat 217 131) = false →
    r (Fin.ofNat 217 125) = true →
    r (Fin.ofNat 217 139) = false →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 114) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 114 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 217 103) = false →
    r (Fin.ofNat 217 107) = false →
    r (Fin.ofNat 217 101) = true →
    r (Fin.ofNat 217 115) = false →
    r (Fin.ofNat 217 121) = false →
    r (Fin.ofNat 217 123) = false →
    r (Fin.ofNat 217 119) = false →
    r (Fin.ofNat 217 131) = false →
    r (Fin.ofNat 217 125) = false →
    r (Fin.ofNat 217 129) = true →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 114) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 114 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 217 103) = false →
    r (Fin.ofNat 217 107) = false →
    r (Fin.ofNat 217 101) = true →
    r (Fin.ofNat 217 115) = false →
    r (Fin.ofNat 217 121) = false →
    r (Fin.ofNat 217 123) = false →
    r (Fin.ofNat 217 119) = false →
    r (Fin.ofNat 217 131) = false →
    r (Fin.ofNat 217 125) = false →
    r (Fin.ofNat 217 129) = false →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 r e108 ep egap ered eblue a0 a1 a2 a3 a4 a5 a6 a7
  cases x0 : r (Fin.ofNat 217 125)
  · cases x1 : r (Fin.ofNat 217 129)
    · exact h4 r e108 ep egap ered eblue a0 a1 a2 a3 a4 a5 a6 a7 x0 x1
    · exact h3 r e108 ep egap ered eblue a0 a1 a2 a3 a4 a5 a6 a7 x0 x1
  · cases x1 : r (Fin.ofNat 217 139)
    · exact h2 r e108 ep egap ered eblue a0 a1 a2 a3 a4 a5 a6 a7 x0 x1
    · exact h1 r e108 ep egap ered eblue a0 a1 a2 a3 a4 a5 a6 a7 x0 x1

end OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1
