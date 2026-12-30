// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.26;

import {ERC20} from "@openzeppelin/contracts/token/ERC20/ERC20.sol";
import {ERC4626} from "@openzeppelin/contracts/token/ERC20/extensions/ERC4626.sol";

/// Synthetic six-decimal balances. Only the harness can book simulated losses.
contract TestAsset is ERC20 {
    address private immutable simulator;

    constructor() ERC20("Test units", "TEST") {
        simulator = msg.sender;
        _mint(msg.sender, 10 ** 15);
    }

    function decimals() public pure override returns (uint8) {
        return 6;
    }

    function loss(address account, uint256 amount) external {
        require(msg.sender == simulator);
        _burn(account, amount);
    }
}

/// Unmodified OpenZeppelin accounting for the custodian's investment position.
contract Sleeve is ERC4626 {
    constructor(ERC20 asset_) ERC20("Test sleeve", "SLEEVE") ERC4626(asset_) {}
}
