library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity word_sum is
  generic (width : positive := 8);
  port (x, y : in unsigned(width - 1 downto 0);
        z : out unsigned(width - 1 downto 0));
end entity;

architecture structural of word_sum is
begin
  unit : entity work.addword
    generic map (width => width)
    port map (lhs => x, rhs => y, result => z);
end architecture;
