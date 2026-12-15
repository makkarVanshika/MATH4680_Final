module

public import Noether.Background
public import Noether.PowerSums
public import Noether.PaperVersion
public import Noether.ModernVersion
public import Noether.Equivalence

/-! ## Axioms used

Every theorem in this file should depend only on `propext`, `Classical.choice` and `Quot.sound` (no `sorryAx`). -/

#print axioms Noether.Paper.noether_paper
#print axioms Noether.Modern.noether_bound
#print axioms Noether.paper_iff_modern
