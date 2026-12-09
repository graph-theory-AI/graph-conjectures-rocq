From GC.chromatic.OPG_0_2_graphs_chromatic_number_3 Require Import main(OPG_0_2_graphs_chromatic_number_3).
From GC.chromatic.OPG_0_2_graphs_chromatic_number_3 Require bipartite.

Theorem OPG_0_2_graphs_chromatic_number_3_fails : ~ OPG_0_2_graphs_chromatic_number_3.
Proof. exact bipartite.no_three_chromatic. Qed.

Check (OPG_0_2_graphs_chromatic_number_3_fails :
  ~ GC.chromatic.OPG_0_2_graphs_chromatic_number_3.main.OPG_0_2_graphs_chromatic_number_3).
Print Assumptions OPG_0_2_graphs_chromatic_number_3_fails.
