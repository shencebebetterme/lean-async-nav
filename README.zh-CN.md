# Lean 异步申赎净值对账

投资者先申请申购或赎回，估值方随后更新净值，托管方完成结算，投资者还可以过几期再领取。这个项目用 Lean 4 验证每笔到账能否追溯至原始申请、对应结算期和当时的定价基准，并核对现金、份额和待领余额。

[English](README.md) · [输入规范](docs/trace.md) · [Lean 定理](AsyncNAV.lean) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-async-nav)

## 总账平衡，四笔交易仍然记错了期

一名投资者在第 2 期申请赎回，等到第 4 期也结束后才领取。实际到账 **17,408,000** 个最小资产单位。如果按领取时最新一期的价格计算，结果会变成 **17,688,170**。如果索引器照抄到账金额，却使用最新结算期回填净值，错误就会隐藏在看似平衡的总账里。

实验在内存中的 EVM 执行 [Lagoon v0.5.2](https://github.com/hopperlabsxyz/lagoon-v0/blob/c39fe2ba60e78790558c271f38e01ed300144abd/src/v0.5.2/Vault.sol) 和 [OpenZeppelin ERC-4626](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/v5.0.0/contracts/token/ERC20/extensions/ERC4626.sol) 投资金库。四名申购者和四名赎回者等到两轮结算都结束后，按与申请相反的顺序领取。两条 SQLite 查询读取[同一份合约事件](examples/raw/good.calls.json)。故障由第二条查询刻意引入，实验没有发现或声称合约本身存在该缺陷。

| 申请区块 | 方向 | 正确期号 | 错记期号 | 实际到账 | 按错期价格重算 |
|---:|---|---:|---:|---:|---:|
| 37 | 申购 | 3 | 5 | 29,394,582,979,795,788,125 | 28,928,989,397,413,020,942 |
| 38 | 申购 | 3 | 5 | 39,257,881,798,519,831,448 | 38,636,059,136,980,611,236 |
| 39 | 赎回 | 2 | 4 | 17,408,000 | 17,688,170 |
| 40 | 赎回 | 2 | 4 | 8,192,000 | 8,323,845 |

申购领取的是 18 位小数的金库份额，赎回领取的是 6 位小数的测试资产。表中全部使用最小单位。末列用于衡量错期重算的影响。两份账簿里的实际到账、收款人和余额完全一致。

## 离线验证

使用 [Lean 4.35.0](lean-toolchain) 和带标准 SQLite 模块的 Python 3.10 或更高版本。复验现有样例无需 Node 软件包、钱包、RPC 或密钥。

```sh
lake build
python3 -S scripts/verify.py examples/good.json
python3 -S scripts/verify.py examples/bad.json   # 预期退出码为 1
./scripts/check.sh
```

| 记录 | 结算轮数 | 申购 / 赎回笔数 | 外部重估变动 | 实付资产 | 资产 / 份额尾差 | 退出码 |
|---|---:|---:|---:|---:|---:|---:|
| [单轮结算](examples/baseline.json) | 1 | 1 / 1 | +6,400,000 | 2,012,799 | 0 / 0 | 0 |
| [按方向和请求 ID 关联](examples/good.json) | 2 | 4 / 4 | +41,200,046 | 33,923,844 | 1 / 1 | 0 |
| [先下跌再部分回升](examples/alternate.json) | 2 | 4 / 4 | −2,880,048 | 22,886,665 | 1 / 1 | 0 |
| [误用领取时最近一期](examples/bad.json) | 2 | 4 / 4 | +41,200,046 | 33,923,844 | 1 / 1 | 1 |

最后一行的 `balanced` 和 `verified` 都为真。前者表示三项总额平衡，后者表示内核验证了拒绝证明和 `drifts` 中的四笔错期记录。退出码 0 表示接受，1 表示已证明该记录无效，2 表示输入格式、证书匹配或工具出错。

```sh
out=$(mktemp -d)
python3 -S scripts/from_calls.py examples/raw/good.calls.json "$out/window.json"
python3 -S scripts/verify.py "$out/window.json" --write "$out/Checked.lean"
python3 -S scripts/verify.py "$out/window.json" --verify "$out/Checked.lean"
python3 -S scripts/from_calls.py examples/raw/good.calls.json "$out/latest.json" --latest
cmp "$out/latest.json" examples/bad.json
```

证书用 SHA-256 绑定输入 JSON 的原始字节。验证脚本从严格校验的字段重新构造 Lean 数据，与指定证书逐字节比较，只执行本地重新生成的代码。Lean 使用 `--trust=0` 和 `decide +kernel` 核验结论及报告数值。

## 对任意接受记录成立的性质

[AsyncNAV.sound](AsyncNAV.lean) 证明 `check t = true → Valid t`，`complete` 给出同一模型下的逆命题。执行时逐笔检查观测数据，整体守恒关系由归纳证明得出。

* [Order.entitled](AsyncNAV/Ledger.lean) 把账簿的期号、控制人、结算区块、定价基准与原始申请对应起来。实际转出额恰为冻结价格下向下取整的唯一结果。申请、可领取和已领完三个阶段的状态也必须匹配。
* [Rate.dust](AsyncNAV/Rate.lean) 对任意正分母及非空订单列表证明，先汇总再取整与逐笔取整后求和最多相差“笔数减一”个最小单位。若共结算 `k` 轮，资产尾差至多为赎回笔数减 `k`，份额尾差至多为申购笔数减 `k`。
* [Ledger.accrued](AsyncNAV/Ledger.lean) 对每轮先申购、后赎回的状态变化逐步对账。期初托管现金加申购款，等于期末现金、赎回实付额与资产尾差之和。期初供应量加实发份额及份额尾差，等于期末供应量加已销毁份额。
* [Valid.valuationChange](AsyncNAV.lean) 证明，期末净资产等于托管现金加持仓估值。剔除申赎后的外部净值变动，恰好等于持仓赎回价值的增减。正常双轮样例中，持仓估值从 400,000,000 升至 441,200,046。
* [priceInformationNecessary](scripts/pair.lean.in) 使用本次生成的正反例证书证明，即便保留合约观测、每名收款人及实付金额，删除账簿中的定价和期号信息后，也不存在能在所有输入上复现本验证器判断的函数。

## 重跑真实合约

准备 Git、Bash、Node 24 和 npm。安装步骤需要联网下载固定版本的依赖，合约执行全部在本地完成。采集目录必须尚未存在。

```sh
npm ci --ignore-scripts --no-audit --no-fund
./scripts/fetch.sh
out=$(mktemp -d)
python3 -S scripts/capture.py "$out/run"
diff -ru examples "$out/run"
./scripts/check.sh --evm
```

[编译脚本](scripts/evm.mjs) 直接读取 Lagoon 提交 `c39fe2ba60e78790558c271f38e01ed300144abd` 中的 Git 对象，包括 [ERC-7540 实现](https://github.com/hopperlabsxyz/lagoon-v0/blob/c39fe2ba60e78790558c271f38e01ed300144abd/src/v0.5.2/ERC7540.sol)。上游源码按其 [BUSL-1.1 条款](https://github.com/hopperlabsxyz/lagoon-v0/blob/c39fe2ba60e78790558c271f38e01ed300144abd/LICENSE) 单独获取，用于本地非生产实验。[npm 锁文件](package-lock.json) 固定了 OpenZeppelin Contracts 及 Contracts Upgradeable 5.0.0、solc 0.8.26、EthereumJS EVM 10.2.0 和 ethers 6.18.0。[本地测试合约](scripts/Local.sol) 使用模拟余额，通过转入资产模拟增值，通过销毁测试资产模拟损失。

## 适用边界

本项目选用 [ERC-7540](https://ercs.ethereum.org/ERCS/erc-7540) 的一个受限场景。单一异步金库无管理费和业绩费，外部策略的持仓份额及总份额固定。每名控制人每个方向在整个窗口中只有一笔本人操作的完整订单。每轮申赎均结算，所有订单在最后一轮结束后一次领完。部分领取、代理收款、撤销、跨期滚存未履行订单、收费和调仓未纳入模型。

[采集程序](scripts/record.mjs) 使用模拟区块号、本地托管地址与估值角色。内核验证输入观测之间的一致性。回执是否真实完整、ABI 提取是否正确、估值权限及外部净值的经济准确性、链上终局性和已部署字节码与模型的一致性均需另行保证。整个实验没有使用真实资金或市场数据，不构成投资建议。

本项目原创文件使用 [Apache-2.0](LICENSE)，上游源码及外部依赖保留各自许可。
