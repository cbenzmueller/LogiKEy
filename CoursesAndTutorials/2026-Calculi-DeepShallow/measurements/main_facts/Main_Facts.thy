(* Christoph Benzmüller and Luca Pasetto, 2026 *)
theory Main_Facts imports Main begin
ML \<open>
val thy = \<^theory>;
val names = Facts.dest_all (Context.Theory thy) false [] (Global_Theory.facts_of thy)
  |> map #1 |> sort_strings;
File.write (Path.explode (getenv "MAIN_FACTS_OUT")) (cat_lines names ^ "\n")
\<close>
end
