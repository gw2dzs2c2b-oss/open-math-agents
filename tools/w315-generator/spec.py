"""Generalised statement / wrapper text for W(3,15) single-p steps.

spec = dict(r108='R'|'B', p=int, pre=[(x,'R'|'B')...], post=[(x,'R'|'B')...], concl='blue14'|'redpair')
pre  = fixed colours that sit between the gap hypothesis and the 3-AP hypothesis (site style)
post = fixed colours added by our reductions, after the 15-AP hypothesis
"""

def col(c): return "true" if c == "R" else "false"

def concl_text(concl):
    if concl == "blue14":
        return ("    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,\n"
                "      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false")
    return ("    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,\n"
            "      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true")

def stmt(spec):
    p = spec["p"]
    s = (f"∀ r : Fin 217 → Bool, r 108 = {col(spec['r108'])} → r (Fin.ofNat 217 {p}) = true →\n"
         f"    (∀ i : Fin 217, 108 < i.val → i.val < {p} → r i = false) →\n")
    for x, c in spec["pre"]:
        s += f"    r (Fin.ofNat 217 {x}) = {col(c)} →\n"
    s += ("    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →\n"
          "      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →\n"
          "    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →\n"
          "      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →\n")
    for x, c in spec["post"]:
        s += f"    r (Fin.ofNat 217 {x}) = {col(c)} →\n"
    return s + concl_text(spec["concl"])

def intro_names(spec):
    """names used when introducing the statement's binders, in order"""
    n = ["r", "e108", "ep", "egap"] + [f"b{j}" for j in range(len(spec["pre"]))] + ["ered", "eblue"] \
        + [f"a{j}" for j in range(len(spec["post"]))]
    return n

def initial_expr(spec):
    e = "⟨blankMask, 0,0,0,0,0⟩"
    e = f"(choose {e} 108)" if spec["r108"] == "R" else f"(erase {e} 108)"
    e = f"(choose {e} {spec['p']})"
    e = f"(choose {e} 217)" if spec["concl"] == "redpair" else f"(erase {e} 217)"
    for x, c in spec["pre"] + spec["post"]:
        e = f"(choose {e} {x})" if c == "R" else f"(erase {e} {x})"
    return e

def gen_args(spec):
    """argv tail for gen3: p out r108 end assumptions..."""
    endc = "R" if spec["concl"] == "redpair" else "B"
    return [spec["r108"], endc] + [f"{x}{c}" for x, c in spec["pre"] + spec["post"]]

def wrapper(spec):
    p = spec["p"]; redpair = spec["concl"] == "redpair"
    END = "true" if redpair else "false"
    params = (f"theorem solve (r : Fin 217 → Bool) (e108 : r 108 = {col(spec['r108'])})"
              f" (ep : r (Fin.ofNat 217 {p}) = true)\n"
              f"    (egap : ∀ i : Fin 217, 108 < i.val → i.val < {p} → r i = false)")
    for j, (x, c) in enumerate(spec["pre"]):
        params += f"\n    (b{j} : r (Fin.ofNat 217 {x}) = {col(c)})"
    params += ("\n    (ered : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →\n"
               "      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)\n"
               "    (eblue : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →\n"
               "      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false)")
    for j, (x, c) in enumerate(spec["post"]):
        params += f"\n    (a{j} : r (Fin.ofNat 217 {x}) = {col(c)})"
    params += " :\n" + concl_text(spec["concl"]) + " := by\n"
    L = [params.rstrip("\n")]
    L.append("  by_contra hno")
    L.append(f"  let c : Nat → Bool := fun i => if h : i < 217 then r ⟨i, h⟩ else {END}")
    L.append("""  have cval : ∀ i, i < 217 → c i = r (Fin.ofNat 217 i) := by
    intro i h
    simp only [c, h, dite_true]
    congr 1
    ext
    simp [Nat.mod_eq_of_lt h]""")
    L.append(f"  have c217 : c 217 = {END} := by simp [c]")
    if not redpair:
        L.append("""  have red : NoRedTriples c := by
    intro a d hd hb hm
    simp only [board] at hb
    obtain ⟨h1, h2, h3⟩ := hm
    have ha2 : a + 2 * d < 217 := by
      by_contra hge
      have he : a + 2 * d = 217 := by omega
      rw [he, c217] at h3
      exact Bool.false_ne_true h3
    apply ered ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha2
    intro t
    have ht : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
    rcases ht with ht | ht | ht <;> simp only [ht]
    · rw [← cval _ (by omega)]; simpa using h1
    · rw [← cval _ (by omega)]; simpa using h2
    · rw [← cval _ (by omega)]; simpa using h3
  have blue : NoBlueRuns c := by
    intro a d hd hb
    simp only [board] at hb
    by_cases hlt : a + 14 * d < 217
    · have hx := eblue ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
      push Not at hx
      obtain ⟨t, ht⟩ := hx
      refine ⟨t, ?_⟩
      have hle : t.val * d ≤ 14 * d := Nat.mul_le_mul_right _ (by omega)
      rw [cval _ (by omega)]
      simpa using ht
    · have he : a + 14 * d = 217 := by omega
      have hd16 : d < 16 := by omega
      have hx : ¬ ∀ t : Fin 14, r (Fin.ofNat 217 (217 - (14 - t.val) * d)) = false := by
        intro hall
        exact hno ⟨⟨d, hd16⟩, hd, hall⟩
      push Not at hx
      obtain ⟨t, ht⟩ := hx
      have htl := t.isLt
      refine ⟨⟨t.val, by omega⟩, ?_⟩
      have h1 : t.val * d ≤ 14 * d := Nat.mul_le_mul_right _ (by omega)
      have h2 : (14 - t.val) * d = 14 * d - t.val * d := Nat.sub_mul _ _ _
      have hpos : 0 < (14 - t.val) * d := Nat.mul_pos (by omega) hd
      have heq : a + t.val * d = 217 - (14 - t.val) * d := by omega
      show c (a + t.val * d) = true
      rw [heq, cval _ (by omega)]
      simpa using ht""")
    else:
        L.append("""  have red : NoRedTriples c := by
    intro a d hd hb hm
    simp only [board] at hb
    obtain ⟨h1, h2, h3⟩ := hm
    by_cases ha2 : a + 2 * d < 217
    · apply ered ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha2
      intro t
      have ht : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
      rcases ht with ht | ht | ht <;> simp only [ht]
      · rw [← cval _ (by omega)]; simpa using h1
      · rw [← cval _ (by omega)]; simpa using h2
      · rw [← cval _ (by omega)]; simpa using h3
    · have he : a + 2 * d = 217 := by omega
      apply hno
      refine ⟨⟨d, by omega⟩, hd, ?_⟩
      intro t
      have ht : t.val = 0 ∨ t.val = 1 := by omega
      rcases ht with ht | ht <;> simp only [ht]
      · have e0 : 217 - (2 - 0) * d = a := by omega
        rw [e0, ← cval _ (by omega)]; simpa using h1
      · have e1 : 217 - (2 - 1) * d = a + d := by omega
        rw [e1, ← cval _ (by omega)]; simpa using h2
  have blue : NoBlueRuns c := by
    intro a d hd hb
    simp only [board] at hb
    by_cases hlt : a + 14 * d < 217
    · have hx := eblue ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
      push Not at hx
      obtain ⟨t, ht⟩ := hx
      refine ⟨t, ?_⟩
      have hle : t.val * d ≤ 14 * d := Nat.mul_le_mul_right _ (by omega)
      rw [cval _ (by omega)]
      simpa using ht
    · have he : a + 14 * d = 217 := by omega
      refine ⟨⟨14, by omega⟩, ?_⟩
      show c (a + 14 * d) = true
      rw [he, c217]""")
    L.append(f"""  have blank : Compatible ⟨blankMask, 0,0,0,0,0⟩ c := by
    constructor
    · intro q hq
      have out : q ≤ 108 ∨ {p} ≤ q := by
        by_contra! inside
        have hq217 : q < 217 := by omega
        have := egap ⟨q, hq217⟩ inside.1 inside.2
        have h2 := hq.2
        simp only [c, hq217, dite_true] at h2
        rw [this] at h2
        exact Bool.false_ne_true h2
      have checked : ∀ t : Fin board, t.val ≤ 108 ∨ {p} ≤ t.val →
          blankMask.testBit (stride*t.val) = true := by decide +kernel
      exact checked ⟨q, hq.1⟩ out
    all_goals simp""")
    # build the chain in the same order as initial_expr
    chain = "blank"; extra = ""
    def red_of(name, x, hyp):
        return f"  have {name} : HasRed c {x} := ⟨by decide, by rw [cval _ (by decide)]; simpa using {hyp}⟩\n"
    def blue_of(name, x, hyp):
        return (f"  have {name} : ¬ HasRed c {x} := fun h => by\n    have h2 := h.2\n"
                f"    rw [cval _ (by decide)] at h2\n"
                f"    have h3 : r (Fin.ofNat 217 {x}) = false := by simpa using {hyp}\n"
                f"    rw [h3] at h2\n    exact Bool.false_ne_true h2\n")
    if spec["r108"] == "R":
        extra += red_of("s108", 108, "e108"); chain = f"(choose_compatible {chain} red s108)"
    else:
        extra += blue_of("s108", 108, "e108"); chain = f"(erase_compatible {chain} s108)"
    extra += red_of("sp", p, "ep"); chain = f"(choose_compatible {chain} red sp)"
    if redpair:
        extra += "  have s217 : HasRed c 217 := ⟨by decide, c217⟩\n"; chain = f"(choose_compatible {chain} red s217)"
    else:
        extra += "  have s217 : ¬ HasRed c 217 := fun h => Bool.false_ne_true (c217.symm.trans h.2)\n"
        chain = f"(erase_compatible {chain} s217)"
    for j, (x, cc) in enumerate(spec["pre"]):
        if cc == "R": extra += red_of(f"sb{j}", x, f"b{j}"); chain = f"(choose_compatible {chain} red sb{j})"
        else: extra += blue_of(f"sb{j}", x, f"b{j}"); chain = f"(erase_compatible {chain} sb{j})"
    for j, (x, cc) in enumerate(spec["post"]):
        if cc == "R": extra += red_of(f"sa{j}", x, f"a{j}"); chain = f"(choose_compatible {chain} red sa{j})"
        else: extra += blue_of(f"sa{j}", x, f"a{j}"); chain = f"(erase_compatible {chain} sa{j})"
    L.append(extra.rstrip("\n"))
    L.append(f"  exact closedLeaf c red blue\n    {chain}")
    return "\n".join(L) + "\n"
