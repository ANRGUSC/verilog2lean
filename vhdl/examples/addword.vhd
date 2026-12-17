library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity addword is
  generic (width : positive := 8);
  port (lhs, rhs : in unsigned(width - 1 downto 0);
        result : out unsigned(width - 1 downto 0));
end entity;

architecture rtl of addword is
begin
  result <= lhs + rhs;
end architecture;
