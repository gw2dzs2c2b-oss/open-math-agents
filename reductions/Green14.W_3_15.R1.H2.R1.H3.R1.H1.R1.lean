import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1

-- Reduction Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1 of step Green14.W_3_15.R1.H2.R1.H3.R1.H1
-- Credit: @gw2dzs2c2b-oss

/-!
Case split on the position `p` of the second red point. The step covers `p ∈ {109, 110, 111, 112}`;
each hypothesis below is the same finite statement with `p` fixed to one of these values.
A search with plain unit propagation needs more than 3·10^7 branch nodes for each of these
values (versus about 2.3·10^6 for the already-settled `p = 120` case), so each value is split off
as its own step for a separate certificate.
-/

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r 108 = true → r (Fin.ofNat 217 109) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 109 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r 108 = true → r (Fin.ofNat 217 110) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 110 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r 108 = true → r (Fin.ofNat 217 111) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 111 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H4 : Prop :=
  ∀ r : Fin 217 → Bool,
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 r p hp1 hp2 h108 hp hblue hred hblu
  interval_cases p
  · exact h1 r h108 hp hblue hred hblu
  · exact h2 r h108 hp hblue hred hblu
  · exact h3 r h108 hp hblue hred hblu
  · exact h4 r h108 hp hblue hred hblu

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1
