import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1

-- Reduction Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.R1 of step Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4
-- Credit: @gw2dzs2c2b-oss

/-!
Case split on the colours of the positions where a search with unit propagation first branches;
each hypothesis is the step with the colours of one or two more positions fixed.
-/

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r 108 = true → r (Fin.ofNat 217 109) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 109 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 217 95) = false →
    r (Fin.ofNat 217 119) = false →
    r (Fin.ofNat 217 101) = false →
    r (Fin.ofNat 217 113) = false →
    r (Fin.ofNat 217 125) = false →
    r (Fin.ofNat 217 131) = false →
    r (Fin.ofNat 217 116) = false →
    r (Fin.ofNat 217 122) = false →
    r (Fin.ofNat 217 104) = true →
    r (Fin.ofNat 217 137) = true →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r 108 = true → r (Fin.ofNat 217 109) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 109 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 217 95) = false →
    r (Fin.ofNat 217 119) = false →
    r (Fin.ofNat 217 101) = false →
    r (Fin.ofNat 217 113) = false →
    r (Fin.ofNat 217 125) = false →
    r (Fin.ofNat 217 131) = false →
    r (Fin.ofNat 217 116) = false →
    r (Fin.ofNat 217 122) = false →
    r (Fin.ofNat 217 104) = true →
    r (Fin.ofNat 217 137) = false →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r 108 = true → r (Fin.ofNat 217 109) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 109 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 217 95) = false →
    r (Fin.ofNat 217 119) = false →
    r (Fin.ofNat 217 101) = false →
    r (Fin.ofNat 217 113) = false →
    r (Fin.ofNat 217 125) = false →
    r (Fin.ofNat 217 131) = false →
    r (Fin.ofNat 217 116) = false →
    r (Fin.ofNat 217 122) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 128) = true →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H4 : Prop :=
  ∀ r : Fin 217 → Bool,
    r 108 = true → r (Fin.ofNat 217 109) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 109 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 217 95) = false →
    r (Fin.ofNat 217 119) = false →
    r (Fin.ofNat 217 101) = false →
    r (Fin.ofNat 217 113) = false →
    r (Fin.ofNat 217 125) = false →
    r (Fin.ofNat 217 131) = false →
    r (Fin.ofNat 217 116) = false →
    r (Fin.ofNat 217 122) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 128) = false →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 r e108 ep egap ered eblue a0 a1 a2 a3 a4 a5 a6 a7
  cases x0 : r (Fin.ofNat 217 104)
  · cases x1 : r (Fin.ofNat 217 128)
    · exact h4 r e108 ep egap ered eblue a0 a1 a2 a3 a4 a5 a6 a7 x0 x1
    · exact h3 r e108 ep egap ered eblue a0 a1 a2 a3 a4 a5 a6 a7 x0 x1
  · cases x1 : r (Fin.ofNat 217 137)
    · exact h2 r e108 ep egap ered eblue a0 a1 a2 a3 a4 a5 a6 a7 x0 x1
    · exact h1 r e108 ep egap ered eblue a0 a1 a2 a3 a4 a5 a6 a7 x0 x1

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
