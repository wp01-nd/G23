# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.25.0"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo

    from z3 import (
        And,
        BitVec,
        BitVecVal,
        BoolSort,
        BoolVal,
        ForAll,
        Function,
        Implies,
        Int,
        IntSort,
        IntVal,
        Not,
        Solver,
        SolverFor,
        UGT,
        ULE,
        sat,
        simplify,
        substitute,
        unsat,
    )


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Trabalho Prático 3 — Exercício 2: Raiz quadrada inteira

    **Problema.** O programa calcula $\lfloor\sqrt{n}\rfloor$ somando os ímpares
    consecutivos ($1, 3, 5, \dots$), com variáveis inteiras sem sinal de $w$ bits
    ($w$ par) e $0 \le n < B$. O estado de erro é o "overflow" na soma $s+t$.

    **Abordagem.** O programa é modelado como um CFA (locais, guardas e
    transformadores de predicados) e o CFA é codificado em CHCs, nas duas orientações
    (pré e pós-condições). O Spacer do Z3 procura um modelo, isto é, um invariante por
    local: `sat` significa que `error` é inacessível (programa seguro) e `unsat` que é
    acessível. Com isso determina-se o maior $B$ seguro e prova-se a terminação com
    uma função de ranking, também codificada em CHCs.

    **Estrutura.** Ponto 1: o CFA. Ponto 2: os sistemas de CHCs e os limites do Spacer.
    Ponto 3: o maior $B$ seguro. Ponto 4: terminação. No fim, a verificação dos
    modelos devolvidos pelo Spacer.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### CFA — Raiz quadrada inteira

    | Local $\ell$ | Relação de transição $\mathsf{T}_\ell(X, X')$ | Transformador $\mathsf{wp}_\ell(Q)$ |
    | :--- | :--- | :--- |
    | `system` | $n'=n \land r'=r \land s'=s \land t'=t$ | $Q$ |
    | `loop` | $n'=n \land r'=r \land s'=s \land t'=t$ | $Q$ |
    | `body` | $n'=n \land r'=r+1 \land t'=t+2 \land s'=s+t+2$ | $Q[r/r+1,\; t/t+2,\; s/s+t+2]$ |
    | `stop` | $n'=n \land r'=r \land s'=s \land t'=t$ | $Q$ |
    | `error` | $n'=n \land r'=r \land s'=s \land t'=t$ | $Q$ |

    | Ramo $\ell \to \ell'$ | Guarda $\mathsf{sw}_{\ell,\ell'}$ |
    | :--- | :--- |
    | `system -> loop` | $0 \le n < B \land r = 0 \land s = 1 \land t = 1$ |
    | `loop -> body` | $s \le n$ |
    | `loop -> stop` | $s > n$ |
    | `body -> loop` | $s \le 2^w - 1$ |
    | `body -> error` | $s > 2^w - 1$ |

    * **Local `stop` (pós-condição):** $r^2 \le n \land n < (r + 1)^2$.
    * **Local `error`:** *overflow* na soma $s + t$ (com $t$ já atualizado), devendo ser inacessível em execuções seguras.
    """)
    return


@app.cell
def _():
    # Enunciado (R1): "Uma estrutura de dados... que descreve os locais, os ramos com a sua guarda, a relação de transição T_ℓ de cada local... parametrizada por w e B e pelo tipo das variáveis (BitVec ou Int)."
    def fazer_wp(variaveis):
        n, r, s, t = variaveis

        def wp(l, Q):
            if l == "body":
                return substitute(Q, (r, r + 1), (s, s + t + 2), (t, t + 2))
            return Q

        return wp


    def criar_cfa(w, B, tipo="Int"):
        L = 2**w - 1
        locs = ["system", "loop", "body", "stop", "error"]

        if tipo == "Int":
            n, r, s, t = [Int(v) for v in ("n", "r", "s", "t")]
            n_, r_, s_, t_ = [Int(v + "_") for v in ("n", "r", "s", "t")]
            c0, c1, c2, cB, cL = IntVal(0), IntVal(1), IntVal(2), IntVal(B), IntVal(L)
            le_op = lambda a, b: a <= b
            gt_op = lambda a, b: a > b

            ramos = [
                ("system", "loop", And(le_op(c0, n), gt_op(cB, n), r == c0, s == c1, t == c1)),
                ("loop", "body", le_op(s, n)),
                ("loop", "stop", gt_op(s, n)),
                ("body", "loop", le_op(s, cL)),
                ("body", "error", gt_op(s, cL)),
            ]

            transicoes = {
                "system": And(n_ == n, r_ == r, s_ == s, t_ == t),
                "loop": And(n_ == n, r_ == r, s_ == s, t_ == t),
                "body": And(n_ == n, r_ == r + c1, t_ == t + c2, s_ == s + t + c2),
                "stop": And(n_ == n, r_ == r, s_ == s, t_ == t),
                "error": And(n_ == n, r_ == r, s_ == s, t_ == t),
            }

            pos = And(le_op(r * r, n), gt_op((r + c1) * (r + c1), n))
            sorts = [IntSort(), IntSort(), IntSort(), IntSort()]

            return {
                "w": w, "B": B, "tipo": tipo, "L": L,
                "vars": [n, r, s, t], "vars_next": [n_, r_, s_, t_],
                "sorts": sorts, "locs": locs,
                "init": "system", "stop": "stop", "error": "error",
                "ramos": ramos, "transicoes": transicoes, "post": pos,
                "le": le_op, "gt": gt_op,
                "wp": fazer_wp([n, r, s, t]),         
            }

        largura = 2 * w + 2
        n, r, s, t = [BitVec(v, largura) for v in ("n", "r", "s", "t")]
        n_, r_, s_, t_ = [BitVec(v + "_", largura) for v in ("n", "r", "s", "t")]
        c0 = BitVecVal(0, largura)
        c1 = BitVecVal(1, largura)
        c2 = BitVecVal(2, largura)
        cB = BitVecVal(B, largura)
        cL = BitVecVal(L, largura)
        le_op = ULE
        gt_op = UGT

        ramos = [
            ("system", "loop", And(le_op(c0, n), gt_op(cB, n), r == c0, s == c1, t == c1)),
            ("loop", "body", le_op(s, n)),
            ("loop", "stop", gt_op(s, n)),
            ("body", "loop", le_op(s, cL)),
            ("body", "error", gt_op(s, cL)),
        ]

        transicoes = {
            "system": And(n_ == n, r_ == r, s_ == s, t_ == t),
            "loop": And(n_ == n, r_ == r, s_ == s, t_ == t),
            "body": And(n_ == n, r_ == r + c1, t_ == t + c2, s_ == s + t + c2),
            "stop": And(n_ == n, r_ == r, s_ == s, t_ == t),
            "error": And(n_ == n, r_ == r, s_ == s, t_ == t),
        }

        pos = And(le_op(r * r, n), gt_op((r + c1) * (r + c1), n))
        sorts = [v.sort() for v in (n, r, s, t)]

        return {
            "w": w, "B": B, "tipo": tipo, "L": L, "largura": largura,
            "vars": [n, r, s, t], "vars_next": [n_, r_, s_, t_],
            "sorts": sorts, "locs": locs,
            "init": "system", "stop": "stop", "error": "error",
            "ramos": ramos, "transicoes": transicoes, "post": pos,
            "le": le_op, "gt": gt_op,
            "wp": fazer_wp([n, r, s, t]),             
        }

    return (criar_cfa,)


@app.cell
def _(criar_cfa):
    # Enunciado (R1): "Inclui também uma função wp(l, Q) que devolve o predicado wp_ℓ(Q) para cada local ℓ."
    cfa_int = criar_cfa(4, 10, tipo="Int")
    cfa_bv = criar_cfa(6, 10, tipo="BitVec")

    print("Locais:", cfa_int["locs"])
    _n, _r, _s, _t = cfa_int["vars"]
    print("wp Int:", cfa_int["wp"]("body", _s <= _n))
    _n, _r, _s, _t = cfa_bv["vars"]
    print("wp BitVec:", cfa_bv["wp"]("body", ULE(_s, _n)))
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Ponto 1: o CFA

    O CFA é construído por `criar_cfa(w, B, tipo)` e guardado num dicionário com os locais, os ramos (com guardas), a transição `T` de cada local e a função `wp(l, Q)`. Serve para `Int` e `BitVec` e é usado em todos os pontos.

    - **Locais:** `system`, `loop` (o `while`), `body` (o corpo do ciclo), `stop` e `error`.
    - **Guardas:** avaliam-se no estado **depois** da transição do local de origem.
    - **`wp`:** só `body` altera variáveis, e aí é a substituição $Q[r/r+1,\ s/s+t+2,\ t/t+2]$. Nos outros locais é $Q$.
    """)
    return


@app.cell
def _():
    # Enunciado (R2): "Duas funções, chcs_pre(cfa) e chcs_pos(cfa)... uma variável de predicado por local... Uma função spacer(chcs, timeout) resolve o sistema e devolve sat, unsat ou unknown."
    def chcs_pre(cfa):
        X, X_ = cfa["vars"], cfa["vars_next"]
        P_fn = {l: Function("P_" + l, *(cfa["sorts"] + [BoolSort()])) for l in cfa["locs"]}
        P = {l: P_fn[l](*X) for l in cfa["locs"]}
        P_ = {l: P_fn[l](*X_) for l in cfa["locs"]}

        regras = [(X, Implies(BoolVal(True), P[cfa["init"]]))]
        mapa = list(zip(X, X_))
        for orig, dest, guarda in cfa["ramos"]:
            guarda_next = substitute(guarda, *mapa)
            T_orig = cfa["transicoes"][orig]
            regras.append((X + X_, Implies(And(P[orig], T_orig, guarda_next), P_[dest])))
        regras.append((X, Implies(And(P[cfa["stop"]], Not(cfa["post"])), BoolVal(False))))
        regras.append((X, Implies(P[cfa["error"]], BoolVal(False))))

        return {
            "sistema": "pre", "cfa": cfa, "regras": regras,
            "clausulas": [ForAll(v, f) for v, f in regras],
            "predicados": P_fn,
        }


    def chcs_pos(cfa):
        X, X_ = cfa["vars"], cfa["vars_next"]
        Q_fn = {l: Function("Q_" + l, *(cfa["sorts"] + [BoolSort()])) for l in cfa["locs"]}
        Q = {l: Q_fn[l](*X) for l in cfa["locs"]}
        Q_ = {l: Q_fn[l](*X_) for l in cfa["locs"]}

        regras = [(X + X_, Implies(cfa["transicoes"][cfa["init"]], Q_[cfa["init"]]))]
        for orig, dest, guarda in cfa["ramos"]:
            T_dest = cfa["transicoes"][dest]
            regras.append((X + X_, Implies(And(Q[orig], guarda, T_dest), Q_[dest])))
        regras.append((X, Implies(And(Q[cfa["stop"]], Not(cfa["post"])), BoolVal(False))))
        regras.append((X, Implies(Q[cfa["error"]], BoolVal(False))))

        return {
            "sistema": "pos", "cfa": cfa, "regras": regras,
            "clausulas": [ForAll(v, f) for v, f in regras],
            "predicados": Q_fn,
        }


    def spacer(chcs, timeout=5000):
        s = SolverFor("HORN")
        s.set("timeout", timeout)
        s.add(chcs["clausulas"])
        res = s.check()

        if res == sat:
            m = s.model()
            X = chcs["cfa"]["vars"]
            modelo = {loc: m.eval(fn(*X)) for loc, fn in chcs["predicados"].items()}
            return "sat", modelo

        if res == unsat:
            try:
                proof = s.proof()
            except Exception:
                proof = None
            return "unsat", proof

        return "unknown", None

    return chcs_pos, chcs_pre, spacer


@app.cell
def _(chcs_pos, chcs_pre, criar_cfa, spacer):
    # Enunciado (Pretende-se 2): "Tentar resolvê-los com o Spacer em BitVec, para w pequeno, e em Int."
    _res = []
    for _tipo in ("Int", "BitVec"):
        for _B in (9, 10):
            _cfa = criar_cfa(4, _B, tipo=_tipo)
            _cfa["post"] = BoolVal(True)
            _r_pre, _ = spacer(chcs_pre(_cfa), timeout=20000)
            _r_pos, _ = spacer(chcs_pos(_cfa), timeout=20000)
            _res.append(f"{_tipo} w=4 B={_B}: PRE={_r_pre} POS={_r_pos}")
    _res
    return


@app.cell
def _(chcs_pos, chcs_pre, criar_cfa, spacer):
    # Enunciado (Pretende-se 2 e Notas técnicas): "documentar os limites encontrados" e "o Spacer pode responder unknown. Documenta o que acontece e a partir de que valores de w."
    import time as _tempo

    _Bmax = lambda w: (2**(w // 2) - 1) ** 2    # B seguro 
    _linhas = []
    for _w in (2, 4, 6):
        for _tipo in ("BitVec", "Int"):
            _cfa = criar_cfa(_w, _Bmax(_w), tipo=_tipo)    # pós-condição r² ≤ n < (r+1)² 
            _t0 = _tempo.time()
            _r_pre, _ = spacer(chcs_pre(_cfa), timeout=10000)
            _t1 = _tempo.time()
            _r_pos, _ = spacer(chcs_pos(_cfa), timeout=10000)
            _t2 = _tempo.time()
            _linhas.append(
                f"w={_w} B={_Bmax(_w)} {_tipo}: "
                f"PRE={_r_pre} ({_t1-_t0:.1f}s) POS={_r_pos} ({_t2-_t1:.1f}s)"
            )
    _linhas
    return


@app.cell
def _(chcs_pre, criar_cfa, spacer):
    # Enunciado (Notas técnicas): "A pós-condição é não-linear, por isso o Spacer pode responder unknown." Esta célula testa se o unknown vem da pós-condição.
    import time as _tempo

    _linhas = []
    for _com_post in (False, True):
        _cfa = criar_cfa(6, 49, tipo="BitVec")
        if not _com_post:
            _cfa["post"] = BoolVal(True)    
        _t0 = _tempo.time()
        _r, _ = spacer(chcs_pre(_cfa), timeout=60000)
        _linhas.append(
            f"w=6 B=49 BitVec, {'com' if _com_post else 'sem'} pós-condição: "
            f"PRE={_r} ({_tempo.time()-_t0:.1f}s)"
        )
    _linhas
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Ponto 2: Sistemas de CHCs e Limites do Spacer

    * **`chcs_pre(cfa)`:** gera o sistema orientado às pré-condições, com um predicado $P_\ell$ por local (estados à entrada de $\ell$).
    * **`chcs_pos(cfa)`:** gera o sistema orientado às pós-condições, com um predicado $Q_\ell$ por local (estados alcançáveis à saída de $\ell$).
    * **`spacer(chcs, timeout)`:** devolve `sat` (existe invariante), `unsat` (o erro ou violação da pós-condição é alcançável) ou `unknown` (limite de tempo ou incompletude).

    ### Limites encontrados

    | Configuração testada | Com pós-condição ($B = B_{\max}$) | Só segurança (`post = True`) |
    | :--- | :--- | :--- |
    | **`BitVec`**, $w = 2$ ($B = 1$) | `sat` (< 1 s) | — *(não testado isoladamente)* |
    | **`BitVec`**, $w = 4$ | `sat`  | `sat` com $B = 9$; `unsat` com $B = 10$ |
    | **`BitVec`**, $w = 6$ ($B = 49$) | `unknown` (timeout 10 s / 60 s) | `sat` |
    | **`Int`**, $w = 2, 4, 6$ | `unknown` (timeout 10 s) | `sat` com $B = 9$ e `unsat` com $B = 10$ (testado com $w = 4$) |
    """)
    return


@app.cell
def _():
    # Enunciado (R3 e Como testar): "Uma função B_max(w), com a fórmula que deduzires e a respetiva justificação" e "execução direta... para todos os 0 ≤ n < 2^w com w ≤ 12... coincide com math.isqrt(n)... o menor n que provoca overflow é consistente com B_max(w)."
    import math as _math

    def B_max(w):
        """Maior B para o qual error é inacessível (w par): (2^(w/2) - 1)^2."""
        return (2**(w // 2) - 1) ** 2

    def executa(n, w):
        """Corre o programa com inteiros de w bits; devolve (r, houve_overflow)."""
        L = 2**w - 1
        r, s, t = 0, 1, 1
        while s <= n:
            r, t = r + 1, t + 2
            s = s + t
            if s > L:
                return r, True
        return r, False

    _linhas = []
    for _w in range(2, 13, 2):
        _menor = None
        for _n in range(2**_w):
            _r, _ov = executa(_n, _w)
            if not _ov:
                assert _r == _math.isqrt(_n), (_w, _n)
            elif _menor is None:
                _menor = _n
        _linhas.append(f"w={_w}: B_max={B_max(_w)}, menor n com overflow={_menor}, coincide={_menor == B_max(_w)}")
    _linhas
    return (B_max,)


@app.cell
def _():
    # Enunciado (Como testar): "que o traço de erro com B+1 é um traço do CFA: respeita as guardas e as transições e termina em error."
    def traco_erro(w, n):
        L = 2**w - 1
        est = (n, 0, 1, 1)
        traco = [("system", est), ("loop", est)]
        while True:
            n_, r, s, t = est
            if s <= n_:
                traco.append(("body", est))
                est = (n_, r + 1, s + t + 2, t + 2)
                if est[2] > L:
                    traco.append(("error", est))
                    return traco
                traco.append(("loop", est))
            else:
                traco.append(("stop", est))
                return traco


    def verifica_traco(cfa, traco):
        X, X_ = cfa["vars"], cfa["vars_next"]
        val = (lambda v: IntVal(v)) if cfa["tipo"] == "Int" else (lambda v: BitVecVal(v, cfa["largura"]))
        guardas = {(o, d): g for o, d, g in cfa["ramos"]}
        ok = traco[0][0] == cfa["init"] and traco[-1][0] == cfa["error"]
        for (l, est), (l2, est2) in zip(traco, traco[1:]):
            g = guardas.get((l, l2))
            if g is None:
                return False
            v1 = [val(v) for v in est]
            v2 = [val(v) for v in est2]
            T_ok = simplify(substitute(cfa["transicoes"][l], *(list(zip(X, v1)) + list(zip(X_, v2))))).eq(BoolVal(True))
            sw_ok = simplify(substitute(g, *list(zip(X, v2)))).eq(BoolVal(True))
            ok = ok and T_ok and sw_ok
        return ok

    return traco_erro, verifica_traco


@app.cell
def _(B_max, traco_erro):
    # Enunciado (R3): "há um traço concreto até error." (exemplo com w=4 e n=9)
    _t = traco_erro(4, B_max(4))
    [f"{l:6} (n, r, s, t) = {e}" for l, e in _t]
    return


@app.cell
def _(B_max, chcs_pos, chcs_pre, criar_cfa, spacer):
    # Enunciado (R3): "a segurança com B = B_max(w): o sistema de CHCs tem modelo."
    _linhas = []
    for _w in (2, 4, 6):
        _B = B_max(_w)
        _cfa = criar_cfa(_w, _B, tipo="BitVec")
        _cfa["post"] = BoolVal(True)
        _r_pre, _ = spacer(chcs_pre(_cfa), timeout=30000)
        _r_pos, _ = spacer(chcs_pos(_cfa), timeout=30000)
        _linhas.append(f"w={_w} B={_B}: PRE={_r_pre} POS={_r_pos}")
    _linhas
    return


@app.cell
def _(
    B_max,
    chcs_pos,
    chcs_pre,
    criar_cfa,
    spacer,
    traco_erro,
    verifica_traco,
):
    # Enunciado (R3): "a insegurança com B+1: o sistema não tem modelo e há um traço concreto até error."
    _linhas = []
    for _w in (2, 4, 6):
        _B1 = B_max(_w) + 1
        _cfa = criar_cfa(_w, _B1, tipo="BitVec")
        _cfa["post"] = BoolVal(True)
        _r_pre, _ = spacer(chcs_pre(_cfa), timeout=30000)
        _r_pos, _ = spacer(chcs_pos(_cfa), timeout=30000)
        _traco = traco_erro(_w, B_max(_w))
        _ok = verifica_traco(_cfa, _traco)
        _linhas.append(
            f"w={_w} B={_B1}: PRE={_r_pre} POS={_r_pos} | "
            f"traço com n={B_max(_w)}: {len(_traco)} passos, válido={_ok}"
        )
    _linhas
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Ponto 3: Maior $B$ seguro ($B_{\max}(w)$)

    A variável $s$ vai passando pelos quadrados perfeitos ($1, 4, 9, 16, \dots$) e só há *overflow* quando ultrapassa o máximo de $w$ bits sem sinal ($2^w - 1$), ou seja, quando atinge $2^w$.

    Como $w$ é par, podemos escrever $2^w$ também como um quadrado: $2^w = \left(2^{w/2}\right)^2$. Comparando as bases, o primeiro quadrado que já não cabe tem base $2^{w/2}$, pelo que o último quadrado seguro — o valor de $s$ na volta imediatamente anterior à do *overflow* — tem base $2^{w/2} - 1$:

    $$B_{\max}(w) = \left(2^{w/2} - 1\right)^2$$


    * **Execução direta ($w \le 12$):** sem *overflow* coincide com `math.isqrt(n)` e o menor $n$ com *overflow* é $B_{\max}(w)$.
    * **CHCs ($w = 2, 4, 6$):** `sat` com $B = B_{\max}(w)$ (seguro) e `unsat` com $B = B_{\max}(w)+1$, gerando um traço válido até `error`.
    """)
    return


@app.function
# Enunciado (R4): "Uma função de ranking ρ(X) e a sua verificação... ρ(X) ≥ 0; ρ(X') < ρ(X) depois de uma iteração... A verificação pode usar CHCs."
def chcs_ranking(cfa, rho):
    X, X_ = cfa["vars"], cfa["vars_next"]
    Inv = Function("Inv", *(cfa["sorts"] + [BoolSort()]))
    guarda_init = [g for o, d, g in cfa["ramos"] if (o, d) == ("system", "loop")][0]
    guarda_loop = [g for o, d, g in cfa["ramos"] if (o, d) == ("loop", "body")][0]
    T_body = cfa["transicoes"]["body"]

    regras = [
        (X, Implies(guarda_init, Inv(*X))),
        (X + X_, Implies(And(Inv(*X), guarda_loop, T_body), Inv(*X_))),
        (X, Implies(And(Inv(*X), guarda_loop, rho(X) < 0), BoolVal(False))),
        (X + X_, Implies(And(Inv(*X), guarda_loop, T_body, rho(X_) >= rho(X)), BoolVal(False))),
    ]
    return {
        "cfa": cfa, "regras": regras,
        "clausulas": [ForAll(v, f) for v, f in regras],
        "predicados": {"loop": Inv},
    }


@app.cell
def _(B_max, criar_cfa, spacer):
    # Enunciado (Pretende-se 4): "Provar que o programa termina sempre, usando uma função de ranking codificada em CHCs."
    _rho = lambda V: V[0] - V[2]  

    _linhas = []
    for _w in (2, 4, 6, 8):
        for _B in (B_max(_w), B_max(_w) + 1):
            _cfa = criar_cfa(_w, _B, tipo="Int")
            _r, _inv = spacer(chcs_ranking(_cfa, _rho), timeout=20000)
            _linhas.append(f"w={_w} B={_B}: ranking n-s -> {_r}")
    _linhas
    return


@app.cell
def _(B_max, criar_cfa, spacer):
    # Enunciado (R4): "em todo o estado acessível do local do ciclo em que a guarda do ciclo é verdadeira" (o Spacer encontra o invariante).
    _cfa = criar_cfa(4, B_max(4), tipo="Int")

    _r, _inv = spacer(chcs_ranking(_cfa, lambda V: V[0] - V[2]), timeout=20000)
    _res = [f"ranking n - s: {_r}"]
    if _r == "sat":
        _res.append(f"invariante em loop: {simplify(_inv['loop'])}")

    _r_mau, _ = spacer(chcs_ranking(_cfa, lambda V: V[2]), timeout=20000)
    _res.append(f"ranking errado (rho = s): {_r_mau}")
    _res
    return


@app.cell
def _():
    # Enunciado (R4): "ρ(X) ≥ 0; ρ(X') < ρ(X) depois de uma iteração." (confirmação por execução direta)
    def verifica_ranking(n):
        r, s, t = 0, 1, 1
        iteracoes = 0
        while s <= n:
            rho = n - s
            assert rho >= 0
            r, t = r + 1, t + 2
            s = s + t
            assert n - s < rho
            iteracoes += 1
        return iteracoes

    _maior = 0
    for _n in range(2**12):
        _maior = max(_maior, verifica_ranking(_n))
    f"ranking confirmado para todo n < 4096; máximo de iterações: {_maior}"
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Ponto 4: Terminação

    Com ranking $\rho = n - s$ e invariante $\mathsf{Inv} \equiv (t \ge 1)$ no `loop`:

    * Como `t` já vem atualizado (`t + 2`), em cada volta temos $s' = s + t + 2 \ge s + 3$, o que faz $\rho$ diminuir estritamente.
    * Enquanto o ciclo corre ($s \le n$), $\rho \ge 0$. Como não há decréscimo infinito em naturais, o ciclo termina em passos finitos.

    Feito em `Int` para evitar *underflow* em `n - s`; o Spacer dá `sat` para $w = 2, 4, 6, 8$ ($B_{\max}$ e $B_{\max}+1$) e rejeita rankings inválidos como $\rho = s$ (`unsat`).
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Verificação dos modelos do Spacer

    `verifica_modelo` substitui cada predicado pela fórmula devolvida pelo Spacer e confirma, regra a regra, que a cláusula é válida. Resultado: modelo verificado nos sistemas `PRE` e `POS` e no sistema do ranking.
    """)
    return


@app.function
# Enunciado (Como testar): "que o modelo devolvido pelo Spacer (quando sat) satisfaz cada CHC do sistema. Cada cláusula, depois de substituídas as incógnitas pelo modelo, deve ser uma fórmula válida."
def verifica_modelo(chcs, modelo):
    cfa = chcs["cfa"]
    X, X_ = cfa["vars"], cfa["vars_next"]
    mapa = list(zip(X, X_))

    # liga cada predicado (P_l, Q_l ou Inv) à fórmula que o Spacer devolveu
    defs = []
    for loc, fn in chcs["predicados"].items():
        defs.append(fn(*X) == modelo[loc])
        defs.append(fn(*X_) == substitute(modelo[loc], *mapa))

    # uma regra é válida se a sua negação for impossível (unsat)
    resultados = []
    for _vars, f in chcs["regras"]:
        sol = Solver()
        sol.set("timeout", 10000)
        sol.add(defs)
        sol.add(Not(f))
        resultados.append(str(sol.check()))
    return all(r == "unsat" for r in resultados), resultados


@app.cell
def _(B_max, chcs_pos, chcs_pre, criar_cfa, spacer):
    # Enunciado (Como testar): verificação dos modelos do Spacer (PRE, POS e ranking).
    _res = []

    for _nome, _gera in (("PRE", chcs_pre), ("POS", chcs_pos)):
        _cfa = criar_cfa(4, B_max(4), tipo="BitVec")
        _chcs = _gera(_cfa)
        _r, _modelo = spacer(_chcs, timeout=20000)
        if _r == "sat":
            _ok, _det = verifica_modelo(_chcs, _modelo)
            _res.append(f"{_nome} BitVec w=4 B=9: sat | modelo verificado: {_ok}")
            _res.append(f"   invariante em loop: {simplify(_modelo['loop'])}")
        else:
            _res.append(f"{_nome} BitVec w=4 B=9: {_r}")

    _cfa = criar_cfa(4, B_max(4), tipo="Int")
    _chcs = chcs_ranking(_cfa, lambda V: V[0] - V[2])
    _r, _modelo = spacer(_chcs, timeout=20000)
    _res.append(f"ranking Int w=4: {_r}")
    if _r == "sat":
        _ok, _det = verifica_modelo(_chcs, _modelo)
        _res.append(f"   modelo verificado: {_ok}")

    _res
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Uso de LLM

    - Conversa: [link](https://share.gemini.google/N7MXB79SSrqJ) https://share.gemini.google/N7MXB79SSrqJ
    """)
    return


if __name__ == "__main__":
    app.run()
