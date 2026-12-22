# Verificação final (22/12/2026)

| Verificação | Máquina | Resultado |
|---|---|---|
| `lake build` limpo (`.lake/build` apagado; cache Mathlib mantido) | autor, macOS arm64 | OK, 8936 jobs, sem avisos (`compilacao_limpa.log`) |
| `scripts/check_axioms.sh` | autor | OK, 93 teoremas, só propext / Classical.choice / Quot.sound (`axiomas.log`) |
| `scripts/leanchecker.sh` | autor | OK, 26 módulos (`leanchecker.log`) |
| CI run 51152445512 (build + grep sorry + leanchecker + axiomas) | GitHub, ubuntu-latest | OK (`ci_run_51152445512.log`) |

Nota: a primeira execução local de `check_axioms.sh`, encadeada depois do build, deixou um log
incompleto (parou antes de `AxiomsPlace.lean`, sem mensagem de falha). Foi repetida
isoladamente e passou (exit 0); o log guardado é o dessa segunda execução.

A recompilação independente é a do CI (máquina limpa, Linux). O auditor (GPT) não recompilou.
